import PairBound

/-! # Finite tests for a missing mark and for a unique carrier

Forced marks belong to the state, not just to the box that first
established them. They can be used even after outward rounding.
-/

noncomputable section
namespace Tammes23.Tree
open Grid
open Example (Free Planar)
set_option maxHeartbeats 1600000

inductive Mark where
  | wall | upper | lower
  deriving DecidableEq

def OnMark : Mark → P → Prop
  | .wall, x => x.1 = Mesh.cPlus/Mesh.sigma
  | .upper, x => Mesh.ArcMark x (1/2) ∧ 0 ≤ x.2
  | .lower, x => Mesh.ArcMark x (17/20) ∧ x.2 ≤ 0

def Reaches (C : Cell) :=
  ∃ i, Mesh.R2 ≤ zz (C.p i) (C.p i) ∨ Mesh.R2 ≤ zz (C.q i) (C.q i)

def Possible (C : Cell) : Mark → Prop
  | .wall => Mesh.W / (Mesh.S / Mesh.M) ≤ C.hi.1
  | .upper => Reaches C ∧ -Mesh.arcA-1 ≤ C.hi.1 ∧ 0 ≤ C.hi.2
  | .lower => Reaches C ∧ -Mesh.arcB-1 ≤ C.hi.1 ∧ C.lo.2 ≤ 0

structure State where
  box : Free → Cell
  tags : Finset (Free × Mark)

def Checked (A : State) := ∀ i, Valid (A.box i)
def Fits (A : State) (p : Free → P) :=
  (∀ i, Holds (A.box i) (p i)) ∧ ∀ i m, (i,m) ∈ A.tags → OnMark m (p i)

def Missing (A : State) (m : Mark) := ∀ i, ¬ Possible (A.box i) m
def Sole (A : State) (m : Mark) (i : Free) := ∀ j, Possible (A.box j) m → j=i
def TagsOK (A B : State) := ∀ i m, (i,m) ∈ B.tags → (i,m) ∈ A.tags ∨ Sole A m i

theorem concave_rad : ConcaveScore (fun x => -rad x) := by
  intro x y t ht hu
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sqdist_nonneg x y)
  have eq : -rad (along x y t)-interp t (-rad x) (-rad y) = t*(1-t)*dsq x y := by
    simp only [along,interp,rad,dsq]; ring
  exact sub_nonneg.mp (eq ▸ h)

theorem radius_lift (v : Pt) : (zz v v:ℝ) = scale*rad (pt v) := by
  have h := energy_scale Mesh.m_pos v
  unfold ell energy at h
  simp only [Int.cast_add,Int.cast_pow] at h
  simp only [zz,Int.cast_add,Int.cast_mul,scale,pt]
  linarith only [h]

theorem reaches_test {C : Cell} (ok : Valid C) {x : P} (inside : Holds C x)
    (hc : rad x = Mesh.radius^2) : Reaches C := by
  obtain ⟨v,hv,hm⟩ := vertex_has_small ok inside concave_rad
  have low : (Mesh.R2:ℝ) < scale*rad x := by rw [hc];exact Mesh.radius_lo
  have hv' : (Mesh.R2:ℝ) ≤ (zz v v:ℝ) := by
    rw [radius_lift]
    exact low.le.trans (mul_le_mul_of_nonneg_left (le_of_neg_le_neg hm) scale_pos.le)
  have hvz : Mesh.R2 ≤ zz v v := by exact_mod_cast hv'
  obtain ⟨i,hp|hq⟩ := hv
  · exact ⟨i,Or.inl (hp ▸ hvz)⟩
  · exact ⟨i,Or.inr (hq ▸ hvz)⟩

theorem carrier {C : Cell} (ok : Valid C) {x : P} (inside : Holds C x)
    {m : Mark} (h : OnMark m x) : Possible C m := by
  have box := inside_box ok inside
  cases m with
  | wall => exact Mesh.wall_carrier box h
  | upper =>
    have a := Mesh.arc_carrier box h.1 Mesh.arc_thresholds.1
    exact ⟨reaches_test ok inside h.1.1,a.1,a.2.1 h.2⟩
  | lower =>
    have a := Mesh.arc_carrier box h.1 Mesh.arc_thresholds.2
    exact ⟨reaches_test ok inside h.1.1,a.1,a.2.2 h.2⟩

theorem has_carrier {p : Free → P} (hp : Planar p) (m : Mark) : ∃ i, OnMark m (p i) := by
  cases m with
  | wall => exact hp.2.2.2.2
  | upper => exact hp.2.2.1
  | lower => exact hp.2.2.2.1

variable {A B : State} {p : Free → P} {m : Mark}

theorem not_missing (ha : Checked A) (hp : Planar p) (h : Fits A p) (miss : Missing A m) : False := by
  obtain ⟨i,hi⟩ := has_carrier hp m
  exact miss i (carrier (ha i) (h.1 i) hi)

theorem valid_tags (ha : Checked A) (hp : Planar p) (h : Fits A p)
    (tags : TagsOK A B) (i : Free) (m : Mark) (flag : (i,m) ∈ B.tags) : OnMark m (p i) := by
  rcases tags _ _ flag with old|sole
  · exact h.2 i m old
  obtain ⟨j,hj⟩ := has_carrier hp m
  have eq := sole j (carrier (ha j) (h.1 j) hj)
  exact eq ▸ hj

end Tammes23.Tree
