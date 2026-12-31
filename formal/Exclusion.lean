import Interpolation
import Mathlib.Data.Fintype.BigOperators

/-!
# Rectangle rows and nonnegative linear combinations

A rectangle may collapse in either coordinate. We interpolate the unit
parameters and physical coordinates with the same four weights. Arbitrary
slopes are allowed, so the proof has no dependence on slope heuristics.
-/

noncomputable section
open Finset
namespace Tammes23

abbrev Corner := Bool × Bool

def corner (b : Corner) : P := (if b.1 then 1 else 0, if b.2 then 1 else 0)

def mix (x : P) (b : Corner) : ℝ :=
  (if b.1 then x.1 else 1-x.1) * (if b.2 then x.2 else 1-x.2)

def phys (l u x : P) : P := (l.1+(u.1-l.1)*x.1, l.2+(u.2-l.2)*x.2)

theorem corner_mean {x : P} (hx : InBox (0,0) (1,1) x) (l u : P) :
    Mean (mix x) (fun b => phys l u (corner b)) (phys l u x) := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  constructor
  · rintro ⟨i,j⟩
    apply mul_nonneg
    · split
      · exact ha
      · exact sub_nonneg.mpr hb
    · split
      · exact hc
      · exact sub_nonneg.mpr hd
  all_goals
    simp [Fintype.sum_prod_type, mix, corner, phys]
    ring

theorem corner_unit {x : P} (hx : InBox (0,0) (1,1) x) : Mean (mix x) corner x := by
  have unit (a : P) : phys (0,0) (1,1) a = a := by simp [phys]
  simpa only [unit] using corner_mean hx (0,0) (1,1)

theorem physical_in_box {l u : P} (h1 : l.1 ≤ u.1) (h2 : l.2 ≤ u.2)
    (b : Corner) : InBox l u (phys l u (corner b)) := by
  rcases b with ⟨i,j⟩
  cases i <;> cases j <;> simp [InBox, phys, corner, h1, h2]

def form (a x : P) : ℝ := a.1*x.1 + a.2*x.2

theorem avg_form {ι : Type*} [Fintype ι] {w : ι → ℝ} {v : ι → P} {s : P}
    (h : Mean w v s) (a : P) : (∑ i, w i * form a (v i)) = form a s := by
  have step (i : ι) : w i * form a (v i) =
      (w i * (v i).1)*a.1 + (w i * (v i).2)*a.2 := by unfold form; ring
  simp only [step, sum_add_distrib, ← sum_mul, h.fst, h.snd]
  unfold form
  ring

theorem unary_row {x a : P} (hx : InBox (0,0) (1,1) x)
    {F : Corner → ℝ} {b : ℝ}
    (hb : ∀ i, form a (corner i) - F i ≤ b)
    (feasible : (∑ i, mix x i * F i) ≤ 0) : form a x ≤ b := by
  have h := corner_unit hx
  have hh := avg_le h.pos hb
  simp only [mul_sub, sum_sub_distrib, avg_form h, avg_const h.total] at hh
  linarith

theorem binary_row {x y a d : P} (hx : InBox (0,0) (1,1) x) (hy : InBox (0,0) (1,1) y)
    {F : Corner → Corner → ℝ} {b : ℝ}
    (hb : ∀ i j, form a (corner i) + form d (corner j) - F i j ≤ b)
    (feasible : (∑ i, mix x i * ∑ j, mix y j * F i j) ≤ 0) :
    form a x + form d y ≤ b := by
  have h := corner_unit hx
  have h' := corner_unit hy
  have onY (i : Corner) := avg_le h'.pos (hb i)
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, avg_form h',
    avg_const h'.total] at onY
  have hh := avg_le h.pos onY
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, avg_form h,
    avg_const h.total] at hh
  linarith

theorem separated_implies_row {x y a d l u l' u' : P}
    (hx : InBox (0,0) (1,1) x) (hy : InBox (0,0) (1,1) y)
    (h1 : l'.1 ≤ u'.1) (h2 : l'.2 ≤ u'.2)
    {c k : ℝ} (hc : c < 1) (hk : k ≤ (1-c)/2)
    (ht : rad (phys l' u' y) ≤ (1+c)/(1-c))
    (sep : inner3 (stereo (phys l u x)) (stereo (phys l' u' y)) ≤ c)
    {F : Corner → Corner → ℝ} {b scale : ℝ} (hscale : 0 < scale)
    (floor : ∀ i j, scale * F i j ≤
       score k (phys l u (corner i)) (phys l' u' (corner j)) -
       correction k (phys l u (corner i)) (dsq u' l'))
    (hb : ∀ i j, form a (corner i) + form d (corner j) - F i j ≤ b) :
    form a x + form d y ≤ b := by
  apply binary_row hx hy hb
  have bound := boundary_correction (corner_mean hx l u) (corner_mean hy l' u')
    (physical_in_box h1 h2) hc hk ht
  have hf := avg_le (corner_unit hx).pos (fun i => avg_le (corner_unit hy).pos (floor i))
  have hsep := le_trans (score_monotone hk _ _) ((chart_separation _ _).mp sep)
  have hsum := le_trans hf (le_trans bound hsep)
  have push (t s : ℝ) : t * (scale * s) = scale * (t * s) := by ring
  simp only [push, ← mul_sum] at hsum
  exact nonpos_of_mul_nonpos_right hsum hscale

theorem box_min {a x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : min 0 a ≤ a*x := by
  rcases le_total 0 a with ha | ha
  · exact le_trans (min_le_left _ _) (mul_nonneg ha hx)
  · have h := mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hx')
    exact le_trans (min_le_right _ _) (by linarith)

/-- Farkas exclusion, in arbitrary dimension and with any finite list of rows. -/
theorem dual_exclusion {R J : Type*} [Fintype R] [Fintype J]
    {a : R → J → ℝ} {b w : R → ℝ} (hw : ∀ i, 0 ≤ w i)
    (cert : (∑ i, w i*b i) < ∑ j, min 0 (∑ i, w i*a i j)) :
    ¬ ∃ x : J → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ (∀ i, ∑ j, a i j*x j ≤ b i) := by
  rintro ⟨x,hx,hrow⟩
  have upper := avg_le hw hrow
  simp only [mul_sum, ← mul_assoc] at upper
  rw [sum_comm] at upper
  have bound (j : J) : min 0 (∑ i, w i*a i j) ≤ ∑ i, w i*a i j*x j := by
    rw [← sum_mul]
    exact box_min (hx j).1 (hx j).2
  exact (not_le.mpr cert) (le_trans (sum_le_sum fun j _ => bound j) upper)

end Tammes23
