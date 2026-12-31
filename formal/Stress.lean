import Interpolation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# One-sided stress bound

T is a left inverse, including the restriction to the selected rows.
The argument does not enumerate the vertices of the velocity polytope.
The cap b is not assumed positive: that follows from the stress.
-/

noncomputable section
open Finset
namespace Tammes23

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]

def slackWt (w r : ι → ℝ) (b : ℝ) (i : ι) := w i*(b-r i)

theorem mass {w r : ι → ℝ} (hw : ∑ i, w i = 1) (stress : ∑ i, w i*r i = 0)
    (b : ℝ) : (∑ i, slackWt w r b i) = b := by
  simp only [slackWt, mul_sub, sum_sub_distrib, ← sum_mul, hw, stress, one_mul, sub_zero]

variable [DecidableEq ι]

def direction (w : ι → ℝ) (i j : ι) : ℝ := 1 - if j = i then (w i)⁻¹ else 0

theorem decompose {w r : ι → ℝ} (hw : ∑ i, w i = 1) (hp : ∀ i, 0 < w i)
    (stress : ∑ i, w i*r i = 0) (b : ℝ) :
    (∑ i, slackWt w r b i • direction w i) = r := by
  ext j
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, direction, mul_sub, mul_one,
    sum_sub_distrib, mass hw stress, mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp only [mem_univ, if_true, slackWt]
  have hj := (hp j).ne'
  field_simp
  ring

theorem stress_bound {w : ι → ℝ} (hw : ∑ i, w i = 1) (hp : ∀ i, 0 < w i)
    (A : W →ₗ[ℝ] (ι → ℝ)) (T : (ι → ℝ) →ₗ[ℝ] W)
    (leftInv : ∀ v, T (A v) = v) (stress : ∀ v, ∑ i, w i * A v i = 0)
    {b C : ℝ} (vertices : ∀ i, ‖T (direction w i)‖ ≤ C)
    (v : W) (cap : ∀ i, A v i ≤ b) : 0 ≤ b ∧ ‖v‖ ≤ b*C := by
  let massAt := slackWt w (A v) b
  have h0 (i : ι) : 0 ≤ massAt i := mul_nonneg (hp i).le (sub_nonneg.mpr (cap i))
  have hb : ∑ i, massAt i = b := mass hw (stress v) b
  have rep : (∑ i, massAt i • T (direction w i)) = v := by
    have h := congrArg T (decompose hw hp (stress v) b)
    simpa only [map_sum, map_smul, leftInv] using h
  refine ⟨hb ▸ sum_nonneg (fun i _ => h0 i), ?_⟩
  calc
    ‖v‖ = ‖∑ i, massAt i • T (direction w i)‖ := congrArg norm rep.symm
    _ ≤ ∑ i, ‖massAt i • T (direction w i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, massAt i * C := sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 i)]
      exact mul_le_mul_of_nonneg_left (vertices i) (h0 i)
    _ = b*C := by rw [← sum_mul, hb]

omit [DecidableEq ι] in
theorem sole_release {w r : ι → ℝ} {a : ι} (hw : ∑ i, w i = 1)
    (hp : 0 < w a) (stress : ∑ i, w i*r i = 0)
    (rest : ∀ i, i ≠ a → r i = 1) :
    r a = 1 - 1/w a ∧ r a < 1 := by
  have h := mass hw stress 1
  rw [sum_eq_single a] at h
  · unfold slackWt at h
    have hh : r a = 1-1/w a := by field_simp; linarith
    exact ⟨hh, by rw [hh]; exact sub_lt_self _ (one_div_pos.mpr hp)⟩
  · intro i _ hne
    simp [slackWt, rest i hne]
  · simp

end Tammes23
