import DualData
import Growth

/-! # A one-sided inverse with bounded errors

The rows p j reconstruct a velocity from the slacks. The single positive
row b bounds the Euclidean norm of every reconstruction column. Neither
their reconstruction nor their equilibrium needs to be exact.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxHeartbeats 1000000

theorem coord_le {v : Col → ℝ} {d : ℝ} (hd : 0 ≤ d) (hv : ∑ j, v j ^ 2 = d^2)
    (i : Col) : |v i| ≤ d := by
  apply le_of_sq_le_sq _ hd
  rw [sq_abs,← hv]
  exact single_le_sum (f:=fun j => v j^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem col_card : Fintype.card Col = 66 := by
  simp [Col,Site,Axis]

theorem one_sided_dual (b : Edge → ℝ) (p : Col → Edge → ℝ)
    (hb : ∀ e, 0 ≤ b e) (hs : ∑ e, b e = 900699/100)
    (hp : ∀ e, ∑ j, p j e ^ 2 ≤ b e ^ 2) (hp0 : ∀ j, ∑ e, p j e = 0)
    (a : Edge → ℝ) (v : Col → ℝ) {d B : ℝ} (hd : 0 ≤ d) (hv : ∑ j, v j ^ 2 = d^2)
    (ha : ∀ e, a e ≤ B) (equil : |∑ e, b e*a e| ≤ d/10^9)
    (inv : ∀ j, |(∑ e, p j e*a e)+v j| ≤ d/10^9) :
    1/9007*d ≤ B := by
  let s (e : Edge) := B-a e
  have hs0 (e : Edge) : 0 ≤ s e := sub_nonneg.mpr (ha e)
  have mass : (∑ e, b e*s e) ≤ 900699/100*B + d/10^9 := by
    simp only [s,mul_sub,sum_sub_distrib,← sum_mul,hs]
    linarith only [(abs_le.mp equil).1]
  have nonneg : 0 ≤ ∑ e, b e*s e := sum_nonneg fun e _ => mul_nonneg (hb e) (hs0 e)
  rcases hd.eq_or_lt with hz | ht
  · linarith
  have row (j : Col) : v j ^ 2 - d^2/10^9 ≤ v j * ∑ e, p j e * s e := by
    have h := mul_le_mul (coord_le hd hv j) (inv j) (abs_nonneg _) hd
    rw [← abs_mul, abs_le] at h
    simp only [s,mul_sub,sum_sub_distrib,← sum_mul,hp0,zero_mul,zero_sub]
    linarith only [h]
  have column (e : Edge) : (∑ j, v j*p j e)*s e ≤ d*(b e*s e) := by
    have h := sum_mul_sq_le_sq_mul_sq univ v (fun j => p j e)
    rw [hv] at h
    have h' : (∑ j, v j*p j e) ≤ d*b e := by
      apply le_of_sq_le_sq _ (mul_nonneg hd (hb e))
      rw [mul_pow]
      exact h.trans (mul_le_mul_of_nonneg_left (hp e) (sq_nonneg d))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h' (hs0 e)
  have h1 := sum_le_sum (s:=univ) (fun j _ => row j)
  have h2 := sum_le_sum (s:=univ) (fun e _ => column e)
  rw [sum_sub_distrib,hv,sum_const,card_univ,col_card,nsmul_eq_mul] at h1
  simp only [mul_sum,← mul_assoc] at h1
  rw [sum_comm] at h1
  simp only [sum_mul,← mul_sum] at h2
  have h3 : d^2-66*(d^2/10^9) ≤ d*(900699/100*B+d/10^9) := by
    norm_num at h1
    exact (by norm_num; linarith only [h1,h2,mul_le_mul_of_nonneg_left mass hd])
  apply le_of_mul_le_mul_left _ ht
  linarith only [h3,sq_nonneg d]

end Tammes23.Example
