import Restoration

/-! # A uniform improvement path for every sufficiently close optimum -/

noncomputable section
namespace Tammes23.Chamber
open Finset
open Example (Packing Label Site Frame frames act first22 OptimalCore Realization configs cap)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6400

abbrev Time := ↥(Set.Icc (0:ℝ) 1)
def returnPath (y w : Packing) (t : ℝ) : Packing := fun i => step t (y i) (w i)
def level (c m t : ℝ) := c+(1-t)*(1+(1/2)*t)*(m-c)

theorem level_le {c m t : ℝ} (h : c ≤ m) (ht : 0 ≤ t) : level c m t ≤ m := by
  unfold level
  linarith only [mul_nonneg ht (sub_nonneg.mpr h),mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h)]

theorem level_strict {c m t : ℝ} (h : c < m) (ht : 0 < t) : level c m t < m := by
  unfold level
  linarith only [mul_pos ht (sub_pos.mpr h),mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h.le)]

theorem return_error {η a : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ budget) (ha : a ≤ (121000*η)^2) :
    a ≤ 1/100 ∧ 101/100*a ≤ (1/2)*η := by
  unfold budget at h1
  have he := mul_le_mul_of_nonneg_left h1 h0
  constructor <;> linarith only [he,h1,ha,h0]

theorem unitize_self {v : V} (h : sq3 v = 1) : unitize v = v := by
  have eh : len v=1 := by rw [len,h,Real.sqrt_one]
  simp [unitize,eh]

theorem return_start {y : Packing} {m : ℝ} (h : y ∈ configs m) (w : Packing) :
    returnPath y w 0 = y := by
  funext i
  have a : blend 0 (y i) (w i)=y i := by simp [blend]
  rw [returnPath,step,a,unitize_self (h.1 _)]

theorem return_end {w : Packing} {c : ℝ} (h : w ∈ configs c) (y : Packing) :
    returnPath y w 1=w := by
  funext i
  have a : blend 1 (y i) (w i)=w i := by simp [blend]
  rw [returnPath,step,a,unitize_self (h.1 _)]

theorem return_fixed {y : Packing} {c : ℝ} (h : y ∈ configs c) (t : ℝ) :
    returnPath y y t=y := by
  funext i
  have a : blend t (y i) (y i)=y i := by ext <;> simp only [blend] <;> ring
  rw [returnPath,step,a,unitize_self (h.1 _)]

variable {y w z : Packing} {m c t : ℝ}

theorem blend_pos (hy : y ∈ configs m) (hw : w ∈ configs c)
    (hs : err2 y w ≤ 1/100) (t : Time) (i : Label) :
    0 < len (blend t.val (y i) (w i)) := by
  have h := mix_estimate (hy.1 i) (hw.1 i) t.property.1 t.property.2
    ((err2_single y w i).trans hs)
  linarith only [h.1]

theorem return_bound (hy : y ∈ configs m) (hw : w ∈ configs c)
    (le : c≤m) (hb : m-c ≤ budget) (close : err2 y w ≤ (121000*(m-c))^2)
    (t : Time) : returnPath y w t.val ∈ configs (level c m t.val) := by
  have h0 := sub_nonneg.mpr le
  have b := return_error h0 hb close
  refine ⟨fun i => unitized (blend_pos hy hw b.1 t i),?_⟩
  intro i j ne
  have h : chord (y i) (w i)+chord (y j) (w j) ≤ err2 y w := by
    have a := sum_le_sum_of_subset_of_nonneg (f:=fun k => chord (y k) (w k))
      (subset_univ ({i,j} : Finset Label)) (fun _ _ _ => chord_nonneg _ _)
    simpa [err2,ne] using a
  have hr := return_error h0 hb (h.trans close)
  exact pair_interpolation (hy.1 i) (hw.1 i) (hy.1 j) (hw.1 j) t.property.1 t.property.2
    (by linarith only [hy.2 _ _ ne] : inner3 (y i) (y j) ≤ c+(m-c)) (hw.2 _ _ ne) hr.1 hr.2

theorem step_cont {A : Type} [TopologicalSpace A] {u v : A → V} {s : A → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hs : Continuous s)
    (pos : ∀ a, 0 < len (blend (s a) (u a) (v a))) :
    Continuous fun a => step (s a) (u a) (v a) := by
  have f : Continuous (fun a => blend (s a) (u a) (v a)) := by
    have h : Continuous (fun a => 1-s a) := continuous_const.sub hs
    exact ((h.mul hu.fst).add (hs.mul hv.fst)).prodMk
      (((h.mul hu.snd.fst).add (hs.mul hv.snd.fst)).prodMk
        ((h.mul hu.snd.snd).add (hs.mul hv.snd.snd)))
  have g : Continuous (fun a => len (blend (s a) (u a) (v a))) :=
    Real.continuous_sqrt.comp (Example.dot_cont f f)
  have h := fun a => (pos a).ne'
  exact (f.fst.div g h).prodMk ((f.snd.fst.div g h).prodMk (f.snd.snd.div g h))

theorem path_connects (hy : y ∈ configs m) (hw : w ∈ configs c)
    (le : c≤m) (hb : m-c ≤ budget) (close : err2 y w ≤ (121000*(m-c))^2) :
    w ∈ connectedComponentIn (configs m) y := by
  let f (s : Time) := returnPath y w s.val
  have hs := (return_error (sub_nonneg.mpr le) hb close).1
  have cont : Continuous f := continuous_pi fun i =>
    step_cont continuous_const continuous_const continuous_subtype_val (fun t => blend_pos hy hw hs t i)
  have pre : IsPreconnected (Set.range f) := isPreconnected_range cont
  have pos : y ∈ Set.range f := ⟨⟨0,le_rfl,zero_le_one⟩,return_start hy w⟩
  have sub : Set.range f ⊆ configs m := by
    rintro _ ⟨s,rfl⟩
    exact Example.configs_mono (level_le le s.property.1) (return_bound hy hw le hb close s)
  exact pre.subset_connectedComponentIn pos sub ⟨⟨1,zero_le_one,le_rfl⟩,return_end hw y⟩

end Tammes23.Chamber
