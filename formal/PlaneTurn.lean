import ProductSpace
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Paths of orthogonal frames without a chart on the rotation group

Two plane reflections move one axis to its target. Their normals
interpolate without meeting zero, also when the two axes are antipodal.
On the second move they are both perpendicular to the first axis.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Frame Axis act frames dot_subL dot_subR dot_mulL dot_mulR swap_pair
  nz_length length_zero)
set_option maxHeartbeats 2000000

def house (n x : V) := x - (2*inner3 n x / sq3 n) • n

theorem house_preserves {n : V} (hn : 0 < sq3 n) (x y : V) :
    inner3 (house n x) (house n y) = inner3 x y := by
  simp only [house,dot_subL,dot_subR,dot_mulL,dot_mulR,swap_pair x n]
  have e : inner3 n n = sq3 n := rfl
  rw [e]
  have h := hn.ne'
  field_simp
  ring

theorem house_perp {n x : V} (he : inner3 n x = 0) : house n x=x := by simp [house,he]

theorem house_twice {n : V} (hn : 0 < sq3 n) (x : V) : house n (house n x)=x := by
  have hh : inner3 n (house n x) = -inner3 n x := by
    rw [house,dot_subR,dot_mulR,show inner3 n n = sq3 n by rfl,div_mul_cancel₀ _ hn.ne']
    ring
  rw [house,hh,house,mul_neg,neg_div,neg_smul,sub_neg_eq_add,sub_add_cancel]

theorem away {x y : V} (h : x ≠ y) : 0 < sq3 (x-y) :=
  lt_of_not_ge (fun e => h (sub_eq_zero.mp (length_zero e)))

theorem house_target {x y : V} (hx : sq3 x=1) (hy : sq3 y=1) (ne : x ≠ y) :
    house (x-y) x = y := by
  have pos := away ne
  have he : 2*inner3 (x-y) x = sq3 (x-y) := by
    simp only [sq3,dot_subL,dot_subR,swap_pair y x] at hx hy ⊢
    linarith only [hx,hy]
  rw [house,he,div_self pos.ne',one_smul,sub_sub_cancel]

theorem avoid_zero {x y n : V} (hx : sq3 x=1) (hy : sq3 y=1)
    (hn : sq3 n=1) (perp : inner3 n x=0) (ne : x ≠ y) (t : ℝ) :
    0 < sq3 (line n (x-y) t) := by
  by_contra! h
  have eq := length_zero h
  have hh := line_dot n (x-y) x t
  rw [eq,swap_pair _ n,perp,dot_subR,show inner3 x x = 1 from hx] at hh
  have pos := away ne
  simp only [sq3,dot_subL,dot_subR,swap_pair y x] at hx hy pos
  have hp : 0 < 1-inner3 x y := by linarith only [pos,hx,hy]
  have e : t=0 := by
    have v : t*(1-inner3 x y)=0 := by simpa [inner3] using hh.symm
    exact (mul_eq_zero.mp v).resolve_right hp.ne'
  rw [e] at eq
  simp [line] at eq
  rw [eq] at hn
  norm_num [sq3,inner3] at hn

theorem house_cont {v : ℝ → V} (h : Continuous v) (hv : ∀ t, 0<sq3 (v t)) (x : V) :
    Continuous (fun t => house (v t) x) := by
  have b : Continuous (fun t => sq3 (v t)) := Example.dot_cont h h
  exact continuous_const.sub
    (((continuous_const.mul (Example.dot_cont h continuous_const)).div b
      (fun t => (hv t).ne')).smul h)

def formTurn (n x y : V) (R : Frame) (t : ℝ) : Frame :=
  fun i => house (line n (x-y) t) (house n (R i))

theorem aligned_turn (R : OGroup) (i j : Axis) (ne : i ≠ j) {y : V} (hy : sq3 y = 1) :
    ∃ Q ∈ connectedComponent R, Q.val i=y ∧
      ∀ k, k ≠ i → k ≠ j → inner3 y (R.val k)=0 → Q.val k=R.val k := by
  let x := R.val i
  let n := R.val j
  have hn : sq3 n=1 := by simpa [n,sq3] using R.property j j
  have hx : sq3 x=1 := by simpa [x,sq3] using R.property i i
  have perp : inner3 n x=0 := by rw [show inner3 n x=_ from R.property j i,if_neg ne.symm]
  by_cases same : x=y
  · exact ⟨R,mem_connectedComponent,same,fun _ _ _ _ => rfl⟩
  have nz := avoid_zero hx hy hn perp same
  have hn' : 0 < sq3 n := by rw [hn];norm_num
  have good (t : ℝ) : formTurn n x y R.val t ∈ frames := by
    intro a b
    simp only [formTurn,house_preserves (nz t),house_preserves hn']
    exact R.property a b
  let path (t : ℝ) : OGroup := ⟨_,good t⟩
  have cn : Continuous (line n (x-y)) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have cp : Continuous path :=
    (continuous_pi (fun i => house_cont cn nz (house n (R.val i)))).subtype_mk _
  have start : path 0=R := by
    apply Subtype.ext
    funext a
    change house (line n (x-y) 0) (house n (R.val a)) = R.val a
    simp [line,house_twice hn']
  have within : path 1 ∈ connectedComponent R := by
    rw [← start]
    exact (isPreconnected_Icc.image path cp.continuousOn).subset_connectedComponent
      ⟨(0:ℝ),Set.left_mem_Icc.mpr zero_le_one,rfl⟩ ⟨1,Set.right_mem_Icc.mpr zero_le_one,rfl⟩
  have finish (a : Axis) : (path 1).val a = house (x-y) (house n (R.val a)) := by
    change house (line n (x-y) 1) (house n (R.val a)) = _
    simp [line]
  refine ⟨_,within,?_,?_⟩
  · rw [finish,house_perp perp,house_target hx hy same]
  · intro k hki hkj hk
    have nk : inner3 n (R.val k)=0 := (R.property _ _).trans (if_neg hkj.symm)
    have xk : inner3 x (R.val k)=0 := (R.property _ _).trans (if_neg hki.symm)
    rw [finish,house_perp nk,house_perp (by rw [dot_subL,xk,hk,sub_self] : inner3 (x-y) (R.val k)=0)]

end Tammes23.Chamber
