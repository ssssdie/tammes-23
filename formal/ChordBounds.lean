import ReturnPath

/-! # Elementary Euclidean bounds in the coordinate model -/

noncomputable section
namespace Tammes23.Chamber
open Example (Frame frames act isometry dot_subL dot_subR dot_addL dot_addR dot_mulL dot_mulR
  swap_pair turn nz_length)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200

theorem len_bound {x : V} {a : ℝ} (ha : 0 ≤ a) : len x ≤ a ↔ sq3 x ≤ a^2 := by
  rw [← len_sq]
  exact (sq_le_sq₀ (len_nonneg _) ha).symm

theorem len_unit {x : V} (hx : sq3 x=1) : len x=1 := by
  rw [len,hx,Real.sqrt_one]

theorem abs_dot3 (x y : V) : |inner3 x y| ≤ len x * len y :=
  dot_capped (len_nonneg _) (len_nonneg _) (len_sq _).symm.le (len_sq _).symm.le

theorem dot3_le (x y : V) : inner3 x y ≤ len x * len y := (le_abs_self _).trans (abs_dot3 x y)

theorem len_add (x y : V) : len (x+y) ≤ len x + len y := by
  rw [len_bound (add_nonneg (len_nonneg _) (len_nonneg _)),sq3,dot_addL,dot_addR,dot_addR,
    swap_pair y x]
  have a : len x^2 = inner3 x x := len_sq x
  have b : len y^2 = inner3 y y := len_sq y
  linarith only [a,b,dot3_le x y]

theorem len_sub (x y : V) : len (x-y) ≤ len x + len y := by
  rw [len_bound (add_nonneg (len_nonneg _) (len_nonneg _)),sq3,dot_subL,dot_subR,dot_subR,
    swap_pair y x]
  have a : len x^2 = inner3 x x := len_sq x
  have b : len y^2 = inner3 y y := len_sq y
  linarith only [a,b,(abs_le.mp (abs_dot3 x y)).1]

theorem len_chain (x y z : V) : len (x-z) ≤ len (x-y)+len (y-z) := by
  simpa only [sub_add_sub_cancel] using len_add (x-y) (y-z)

theorem len_flip (x y : V) : len (x-y)=len (y-x) := by
  unfold len
  rw [sq3_diff,sq3_diff,chord_flip]

theorem len_smul (a : ℝ) (x : V) : len (a • x) = |a| * len x := by
  have h : sq3 (a • x)=a^2*sq3 x := by rw [sq3,dot_mulL,dot_mulR,sq3];ring
  rw [len,h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs];rfl

theorem len_scale {a : ℝ} (ha : 0≤a) (x : V) : len (a • x)=a*len x := by
  rw [len_smul,abs_of_nonneg ha]

theorem len_rot {R : Frame} (hr : R ∈ frames) (x : V) : len (act R x)=len x := by
  rw [len,sq3,isometry hr];rfl

theorem act_sub (R : Frame) (x y : V) : act R (x-y)=act R x-act R y := by
  simp only [act,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel

theorem blend_vec (t : ℝ) (x y : V) : blend t x y=x+t • (y-x) := by
  ext <;> simp only [blend,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem norm_change {x : V} (hx : 0<len x) (hu : len x ≤ 1) :
    len (unitize x-x)=1-len x := by
  have id : len x • unitize x=x := by
    ext <;> simp only [unitize,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
  have e : unitize x-x=(1-len x) • unitize x := by rw [sub_smul,one_smul,id]
  rw [e,len_scale (sub_nonneg.mpr hu),len_unit (unitized hx),mul_one]

theorem near_center {X : Example.Site → V} {v : V} {c : ℝ}
    (hx : Located X) (hc : c ≤ levelWide) (hv : v ∈ chamber X c) :
    len (safePoint-v) ≤ 1/4000 := by
  rw [len_flip,len_bound (by norm_num : (0:ℝ)≤1/4000),sq3_diff]
  exact safe_cap hx ⟨hv.1,fun i => (hv.2 i).trans hc⟩

end Tammes23.Chamber
