import Chart
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Boundary correction for arbitrary polygonal covers

Neither list of vertices has to lie inside the disk. Only the second *mean*
is assumed to be in the disk. The rectangle bound uses the two independent
coordinate ranges. The final theorem is the single-occupancy test.
-/

noncomputable section
open Finset
namespace Tammes23
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

structure Mean (w : ι → ℝ) (v : ι → P) (s : P) : Prop where
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  fst : ∑ i, w i * (v i).1 = s.1
  snd : ∑ i, w i * (v i).2 = s.2

def variance (w : ι → ℝ) (v : ι → P) (s : P) : ℝ :=
  ∑ i, w i * dsq (v i) s

def correction (k : ℝ) (p : P) (δ : ℝ) : ℝ :=
  max 0 (k * ell p - 1) * (δ / 4)

theorem sqdist_nonneg (p q : P) : 0 ≤ dsq p q := by unfold dsq; positivity

theorem avg_le {w f g : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    ∑ i, w i * f i ≤ ∑ i, w i * g i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem avg_const {w : ι → ℝ} (hw : ∑ i, w i = 1) (a : ℝ) :
    (∑ i, w i * a) = a := by rw [← sum_mul, hw, one_mul]

variable {w : ι → ℝ} {v : ι → P} {s : P}

theorem variance_nonneg (h : Mean w v s) : 0 ≤ variance w v s :=
  sum_nonneg fun i _ => mul_nonneg (h.pos i) (sqdist_nonneg _ _)

theorem parallel_axis (h : Mean w v s) (p : P) :
    (∑ i, w i * dsq (v i) p) = variance w v s + dsq s p := by
  have step (i : ι) :
      w i * dsq (v i) p = w i * dsq (v i) s + w i * dsq s p +
        (w i * (v i).1 - w i * s.1) * (2 * (s.1 - p.1)) +
        (w i * (v i).2 - w i * s.2) * (2 * (s.2 - p.2)) := by
    unfold dsq
    ring
  simp only [step, sum_add_distrib, ← sum_mul, sum_sub_distrib, h.total, h.fst, h.snd,
    one_mul, sub_self, zero_mul, add_zero, variance]

theorem mean_ell (h : Mean w v s) :
    (∑ i, w i * ell (v i)) = ell s + variance w v s := by
  have he (p : P) : ell p = 1 + dsq p (0,0) := by simp [ell, rad, dsq]
  simp only [he, mul_add, mul_one, sum_add_distrib, h.total, parallel_axis h]
  ring

theorem interpolate (h : Mean w v s) (k : ℝ) (t : P) :
    (∑ i, w i * score k (v i) t) =
      score k s t + (k * ell t - 1) * variance w v s := by
  have step (i : ι) : w i * score k (v i) t =
      (w i * ell (v i)) * (k * ell t) - w i * dsq (v i) t := by unfold score; ring
  simp only [step, sum_sub_distrib, ← sum_mul, mean_ell h, parallel_axis h]
  unfold score
  ring

theorem score_comm (k : ℝ) (p q : P) : score k p q = score k q p := by
  unfold score dsq
  ring

theorem box_radius {x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    (x-(l+u)/2)^2 ≤ (u-l)^2 / 4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

def InBox (l u p : P) : Prop := l.1 ≤ p.1 ∧ p.1 ≤ u.1 ∧ l.2 ≤ p.2 ∧ p.2 ≤ u.2

theorem box_variance (h : Mean w v s) {l u : P} (bounds : ∀ i, InBox l u (v i)) :
    variance w v s ≤ dsq u l / 4 := by
  let p : P := ((l.1+u.1)/2, (l.2+u.2)/2)
  have each (i : ι) : dsq (v i) p ≤ dsq u l / 4 := by
    obtain ⟨ha,hb,hc,hd⟩ := bounds i
    simp only [dsq, p]
    linarith [box_radius ha hb, box_radius hc hd]
  have bound := avg_le h.pos each
  rw [avg_const h.total, parallel_axis h] at bound
  linarith [sqdist_nonneg s p]

theorem vertex_lower (h : Mean w v s) {l u : P} (bounds : ∀ i, InBox l u (v i))
    (k : ℝ) (p : P) :
    (∑ i, w i * (score k p (v i) - correction k p (dsq u l))) ≤ score k p s := by
  have pen : (k * ell p - 1) * variance w v s ≤ correction k p (dsq u l) := by
    unfold correction
    exact mul_le_mul (le_max_right _ _) (box_variance h bounds)
      (variance_nonneg h) (le_max_left _ _)
  simp only [mul_sub, sum_sub_distrib, avg_const h.total, score_comm k p, interpolate h]
  linarith

theorem vertex_constant (h : Mean w v s) {l u : P} (bounds : ∀ i, InBox l u (v i))
    {k m : ℝ} {p : P} (hm : ∀ i, m ≤ score k p (v i) - correction k p (dsq u l)) :
    m ≤ score k p s := by
  have step := avg_le h.pos hm
  rw [avg_const h.total] at step
  exact le_trans step (vertex_lower h bounds k p)

variable {μ : κ → ℝ} {z : κ → P} {t : P} {l u : P} {c k : ℝ}

theorem boundary_correction (h : Mean w v s) (h' : Mean μ z t)
    (bounds : ∀ j, InBox l u (z j)) (hc : c < 1) (hk : k ≤ (1-c)/2)
    (ht : rad t ≤ (1+c)/(1-c)) :
    (∑ i, w i * ∑ j, μ j * (score k (v i) (z j) - correction k (v i) (dsq u l))) ≤
      score k s t := by
  apply le_trans (avg_le h.pos (fun i => vertex_lower h' bounds k (v i)))
  rw [interpolate h]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (disk_curvature hc hk ht)) (variance_nonneg h))

theorem separated_pair_excluded (h : Mean w v s) (h' : Mean μ z t)
    (bounds : ∀ j, InBox l u (z j)) (hc : c < 1) (hk : k ≤ (1-c)/2)
    (ht : rad t ≤ (1+c)/(1-c)) {ε : ℝ} (hε : 0 < ε)
    (gap : ∀ i j, ε ≤ score k (v i) (z j) - correction k (v i) (dsq u l)) :
    c < inner3 (stereo s) (stereo t) := by
  have lower (i : ι) := vertex_constant h' bounds (gap i)
  have bound := avg_le h.pos lower
  rw [avg_const h.total, interpolate h] at bound
  have neg := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (disk_curvature hc hk ht)) (variance_nonneg h)
  by_contra! hwrong
  have exactScore := (chart_separation s t).mp hwrong
  linarith [score_monotone hk s t]

end Tammes23
