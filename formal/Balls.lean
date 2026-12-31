import Catalogue

/-! # The physical problem of 23 balls touching a unit ball

The centers below are arbitrary vectors in three-space. Tangency to the
central unit ball fixes their squared norms; their pairwise squared
distances impose nonoverlap. This version includes the numerical radius
enclosure and an equivalence of all equality cases with the spherical ones.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Label Packing configs Realization OptimalCore first22 dot_mulL dot_mulR)
set_option maxHeartbeats 2300000

def Touching (r : ℝ) (p : Packing) :=
  0 < r ∧ (∀ i, sq3 (p i)=(1+r)^2) ∧ ∀ i j, i ≠ j → (2*r)^2 ≤ chord (p i) (p j)

def normed (r : ℝ) (p : Packing) : Packing := fun i => (1+r)⁻¹ • p i
def centers (r : ℝ) (y : Packing) : Packing := fun i => (1+r) • y i
def cosine (r : ℝ) := 1 - 2*(r/(1+r))^2
def sine (c : ℝ) := Real.sqrt ((1-c)/2)
def ballRadius (c : ℝ) := sine c / (1-sine c)

theorem center_inverse {r : ℝ} (hr : 0<r) (p : Packing) : centers r (normed r p)=p := by
  funext i
  rw [centers,normed,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

theorem dist_formula (x y : V) : chord x y = sq3 x + sq3 y - 2*inner3 x y := by
  unfold sq3 chord inner3; ring

theorem centered_iff {r : ℝ} (hr : 0<r) (y : Packing) :
    Touching r (centers r y) ↔ y ∈ configs (cosine r) := by
  have h : 0 < 1+r := by linarith
  have unit (i : Label) : sq3 (centers r y i)=(1+r)^2 ↔ sq3 (y i)=1 := by
    rw [centers,sq3,dot_mulL,dot_mulR,← mul_assoc,← sq]
    exact (mul_eq_left₀ (pow_pos h 2).ne')
  have step (hu : ∀ i, sq3 (centers r y i)=(1+r)^2) (i j : Label) :
      (2*r)^2 ≤ chord (centers r y i) (centers r y j) ↔ inner3 (y i) (y j) ≤ cosine r := by
    rw [dist_formula,hu,hu,centers,centers,dot_mulL,dot_mulR,cosine,div_pow,
      ← mul_div_assoc,le_sub_comm (a:=inner3 (y i) (y j)),div_le_iff₀ (pow_pos h _)]
    constructor <;> intro e <;> linarith only [e]
  constructor
  · rintro ⟨_,hu,hd⟩
    exact ⟨fun i => (unit i).mp (hu i),fun i j hne => (step hu i j).mp (hd i j hne)⟩
  · rintro ⟨hu,hd⟩
    have he := fun i => (unit i).mpr (hu i)
    exact ⟨hr,he,fun i j hne => (step he i j).mpr (hd i j hne)⟩

theorem touching_iff {r : ℝ} (hr : 0<r) (p : Packing) :
    Touching r p ↔ normed r p ∈ configs (cosine r) := by
  simpa only [center_inverse hr] using centered_iff hr (normed r p)

theorem decreasing {r s : ℝ} (hr : 0<r) (h : r<s) : cosine s < cosine r := by
  have pl : 0<1+r := by linarith
  have ph : 0<1+s := by linarith
  have a : r/(1+r) < s/(1+s) := by rw [div_lt_div_iff₀ pl ph]; linarith
  have b : 0<r/(1+r) := div_pos hr pl
  unfold cosine
  nlinarith

theorem ball_value {c : ℝ} {z : Packing} (h : Realization c z) :
    0 < ballRadius c ∧ cosine (ballRadius c)=c := by
  have hc : 0 < (1-c)/2 := by linarith only [h.2.1]
  have hs : 0 < sine c := Real.sqrt_pos_of_pos hc
  have he : sine c^2 = (1-c)/2 := Real.sq_sqrt hc.le
  have hu : 0 < 1-sine c := by nlinarith only [h.1,he]
  refine ⟨div_pos hs hu,?_⟩
  have id : ballRadius c/(1+ballRadius c) = sine c := by
    rw [div_eq_iff (by have := div_pos hs hu; unfold ballRadius; positivity)]
    unfold ballRadius
    field_simp
    ring
  rw [cosine,id,he]
  ring

def RadiusDigits (r : ℝ) :=
  59301280828395698476497238/10^26 < r ∧ r < 59301280828395698476497239/10^26

theorem digits {c : ℝ} {z : Packing} (h : Realization c z) : RadiusDigits (ballRadius c) := by
  obtain ⟨pos,eq⟩ := ball_value h
  have le {a b : ℝ} (h1 : 0<a) (h2 : 0<b) (hc : cosine b < cosine a) : a<b := by
    rcases lt_trichotomy a b with lt|e|gt
    · exact lt
    · exact False.elim (hc.ne (congrArg cosine e.symm))
    · exact False.elim (hc.not_ge (decreasing h2 gt).le)
  constructor
  · apply le (by norm_num) pos
    rw [eq]; exact h.2.1.trans (by norm_num [cosine])
  · apply le pos (by norm_num)
    rw [eq]; exact lt_trans (by norm_num [cosine]) h.1

theorem maximum_radius {c : ℝ} {z : Packing} (h : Realization c z)
    (optimal : OptimalCore c z) :
    Touching (ballRadius c) (centers (ballRadius c) z) ∧
    (∀ (r : ℝ) (p : Packing), Touching r p → r ≤ ballRadius c) ∧
    (∀ y, Touching (ballRadius c) (centers (ballRadius c) y) ↔ y ∈ configs c) := by
  obtain ⟨pos,eq⟩ := ball_value h
  have equiv (y : Packing) := centered_iff pos y
  simp only [eq] at equiv
  refine ⟨(equiv z).mpr (Example.realized_feasible h),?_,equiv⟩
  intro r p hp
  have le := optimal.2.1 _ _ ((touching_iff hp.1 p).mp hp)
  by_contra! gt
  exact (decreasing pos gt).not_ge (eq.trans_le le)

/-- Ball formulation, with the same single discrete premise. -/
theorem touching_23 (trees : Tree.Forest) :
    ∃ (r c : ℝ) (z : Packing), RadiusDigits r ∧ cosine r=c ∧ Realization c z ∧
      Touching r (centers r z) ∧ (∀ (s : ℝ) (p : Packing), Touching s p → s ≤ r) ∧
      (∀ y, Touching r (centers r y) ↔ y ∈ configs c) ∧ Catalogue (first22 z) c := by
  obtain ⟨c,z,h,_,opt,cat⟩ := tammes23 trees
  obtain ⟨attains,maximum,iff⟩ := maximum_radius h opt
  exact ⟨ballRadius c,c,z,digits h,(ball_value h).2,h,attains,maximum,iff,cat⟩

/-- No forest is needed to certify this lower bound on the maximum radius. -/
theorem constructed_balls :
    ∃ (r : ℝ) (p : Packing), RadiusDigits r ∧ Touching r p := by
  obtain ⟨c,z,h⟩ := Example.exact_realization
  obtain ⟨hr,he⟩ := ball_value h
  refine ⟨_,_,digits h,(centered_iff hr z).mpr ?_⟩
  rw [he]; exact Example.realized_feasible h

end Tammes23.Chamber
