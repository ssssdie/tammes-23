import Stress

/-!
# Projective coordinates from a one-sided inverse estimate

F is the vector of slacks after the positive diagonal correction.
Its graph is an affine translate of -A plus an error with small
Lipschitz constant. Comparable points in the image must be identical.
The same one-sided estimate rules out a radial derivative. Existence
of the analytic correction and the inverse-function argument are in
the article.
-/

noncomputable section
namespace Tammes23
variable {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def OneSided (A : W →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ (v : W) (b : ℝ), 0 ≤ b → (∀ e, A v e ≤ b) → ‖v‖ ≤ 9007*b

theorem slacks_inverse [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∑ i, w i = 1) (hp : ∀ i, 0 < w i)
    (A : W →ₗ[ℝ] (ι → ℝ)) (T : (ι → ℝ) →ₗ[ℝ] W)
    (leftInv : ∀ v, T (A v) = v) (stress : ∀ v, ∑ i, w i * A v i = 0)
    (vertices : ∀ i, ‖T (direction w i)‖ ≤ 9007) : OneSided A := by
  intro v b _ h
  have ht := (stress_bound hw hp A T leftInv stress vertices v h).2
  linarith

theorem slack_small {A : W →ₗ[ℝ] (ι → ℝ)} (bound : OneSided A) {v : W}
    (h : ∀ e, A v e ≤ ‖v‖/20000) : v = 0 := by
  have hb := bound v (‖v‖/20000) (by positivity) h
  exact norm_eq_zero.mp (by linarith [norm_nonneg v])

theorem slack_order {A : W →ₗ[ℝ] (ι → ℝ)} (bound : OneSided A)
    {F : W → ι → ℝ} {x y : W}
    (defect : ∀ i, F x i - F y i + A (x-y) i ≤ ‖x-y‖/20000)
    (ord : ∀ i, F y i ≤ F x i) : x = y := by
  apply sub_eq_zero.mp
  apply slack_small bound
  intro i
  linarith [ord i,defect i]

theorem slack_nonzero [Nonempty ι] {A : W →ₗ[ℝ] (ι → ℝ)} (bound : OneSided A)
    {F : W → ι → ℝ} {y : W} (base : ∀ i, 0 < F 0 i)
    (defect : ∀ i, F 0 i - F y i + A (0-y) i ≤ ‖0-y‖/20000) :
    ∃ i, 0 < F y i := by
  by_contra! h
  have hy := slack_order bound defect fun i => (h i).trans (base i).le
  obtain ⟨i⟩ := ‹Nonempty ι›
  subst y
  exact (base i).not_ge (h i)

theorem projective_injective {A : W →ₗ[ℝ] (ι → ℝ)} (bound : OneSided A)
    {F : W → ι → ℝ} {x y : W} {a b : ℝ} {z : ι → ℝ}
    (defect : ∀ i, |F x i - F y i + A (x-y) i| ≤ ‖x-y‖/20000)
    (pos : ∀ i, 0 ≤ z i) (hx : ∀ i, F x i = a*z i) (hy : ∀ i, F y i = b*z i) :
    x = y := by
  rcases le_total b a with h | h
  · refine slack_order bound (F:=F) (fun i => (abs_le.mp (defect i)).2) ?_
    intro i; rw [hx,hy]
    exact mul_le_mul_of_nonneg_right h (pos i)
  · symm
    refine slack_order bound (F:=F) ?_ ?_
    · intro i
      rw [← neg_sub x y, map_neg, Pi.neg_apply, norm_neg]
      linarith [(abs_le.mp (defect i)).1]
    · intro i; rw [hx,hy]
      exact mul_le_mul_of_nonneg_right h (pos i)

theorem not_radial {A : W →ₗ[ℝ] (ι → ℝ)} (bound : OneSided A)
    {v : W} {d : ι → ℝ} (defect : ∀ i, |d i + A v i| ≤ ‖v‖/20000)
    (h : (∀ i, 0 ≤ d i) ∨ (∀ i, d i ≤ 0)) : v = 0 := by
  rcases h with h | h
  · exact slack_small bound fun i => by linarith [h i,(abs_le.mp (defect i)).2]
  · apply neg_eq_zero.mp
    apply slack_small bound
    intro i
    rw [map_neg,Pi.neg_apply,norm_neg]
    linarith [h i,(abs_le.mp (defect i)).1]

theorem correction_estimate {b s g t a : ℝ} (hb : |b-1| ≤ 14/10^6)
    (hs : |s| ≤ 5/10^7) (hg : |g| ≤ 3/2) (ht : |t| ≤ 40)
    (ha : |g+a| ≤ 2/10^6) : |b*g+s*t+a| < 1/20000 := by
  have h1 := mul_le_mul hb hg (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hs ht (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h1 h2
  rw [abs_le] at h1 h2 ha
  rw [abs_lt]; constructor <;> linarith

end Tammes23
