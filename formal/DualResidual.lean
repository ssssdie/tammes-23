import DualMatrix
import DualAction

/-! # Real inverse estimates throughout the box

Forces are bilinear in the multipliers and the coordinates. The integer
test at the centre is lifted to the entire affine image of the unit box.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def mReal (k : Option Col) (i : ℕ) : ℝ := mult k i
def alpha (k : Option Col) (e : Edge) := mReal k e.val/10^20
def diff (x : Col → ℝ) (j : Col) := 10^50*x j-(centerI j:ℝ)

theorem divide_sum {ι : Type} [Fintype ι] (f : ι → ℝ) (d : ℝ) :
    (∑ j, f j)/d = ∑ j, f j/d := by
  simp only [div_eq_mul_inv,sum_mul]

theorem coeff_size (k : Option Col) (i : ℕ) (hi : i < 68) : |mReal k i| ≤ 10^25 := by
  unfold mReal
  exact_mod_cast mult_sizes k ⟨i,hi⟩

theorem force_diff (k : Option Col) (x : Col → ℝ) (j : Col) :
    force (mReal k) (diff x) j = 10^50 * force (mReal k) x j -
      ((force (mult k) centerI j:ℤ):ℝ) := by
  have edge (e : Edge) : edgeCoeff (diff x) e j =
      10^50 * edgeCoeff x e j - ((edgeCoeff centerI e j:ℤ):ℝ) := by
    unfold edgeCoeff diff
    split_ifs <;> push_cast <;> ring
  have rot : moment (mReal k) (diff x) j =
      10^50 * moment (mReal k) x j - ((moment (mult k) centerI j:ℤ):ℝ) := by
    unfold moment axis diff mReal
    split_ifs <;> push_cast <;> ring
  have paired : (∑ e ∈ inc j.1, mReal k e.val * edgeCoeff (diff x) e j) =
      10^50*(∑ e ∈ inc j.1, mReal k e.val * edgeCoeff x e j) -
        ((∑ e ∈ inc j.1, mult k e.val * edgeCoeff centerI e j:ℤ):ℝ) := by
    rw [mul_sum,Int.cast_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    rw [edge,Int.cast_mul]
    unfold mReal
    ring
  unfold force
  rw [paired,rot,Int.cast_add,Int.cast_add,Int.cast_mul]
  unfold diff mReal
  ring

theorem force_error (k : Option Col) (x : Col → ℝ) (hx : ∀ j, |x j| ≤ 10^15) (j : Col) :
    |force (mReal k) x j| ≤ 10^43 := by
  have prod (i : ℕ) (hi : i < 68) (a : Col) :
      |mReal k i * x a| ≤ 10^40 := by
    rw [abs_mul]
    linarith only [mul_le_mul (coeff_size k i hi) (hx a) (abs_nonneg _) (by norm_num)]
  have E (e : Edge) : |mReal k e.val * edgeCoeff x e j| ≤ 2*10^40 := by
    have l := prod e.val (by omega) ((contact e).2,j.2)
    have r := prod e.val (by omega) ((contact e).1,j.2)
    unfold edgeCoeff
    rw [mul_add]
    refine (abs_add_le _ _).trans ?_
    split_ifs <;> try simp only [mul_zero,abs_zero]
    all_goals linarith
  have S : |∑ e : Edge, mReal k e.val*edgeCoeff x e j| ≤ 43*(2*10^40) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have u := sum_le_sum (s:=univ) (fun e _ => E e)
    simpa [Edge] using u
  have R := prod (43+j.1.val) (by omega) j
  have M : |moment (mReal k) x j| ≤ 2*10^40 := by
    have h (a b : ℕ) (ha : a < 68) (hb : b < 68) (i l : Col) :
        |mReal k a*x i - mReal k b*x l| ≤ 2*10^40 := by
      linarith only [abs_sub (mReal k a*x i) (mReal k b*x l),prod a ha i,prod b hb l]
    unfold moment axis
    split_ifs <;> apply h <;> norm_num
  unfold force
  rw [full_incidence,abs_le]
  rw [abs_le] at S R M
  constructor <;> linarith only [S,R,M]

theorem close_forces (x : Col → ℝ) (hx : ∀ j, |diff x j| ≤ 10^15)
    (k : Option Col) (j : Col) :
    |force (mReal k) x j + (if k=some j then 10^20 else 0)| ≤ 10^7 := by
  have hf := force_error k (diff x) hx j
  rw [force_diff,abs_le] at hf
  have hr : |((force (mult k) centerI j:ℤ):ℝ) + (if k=some j then 10^70 else 0)| ≤
      10^56 := by
    have h := all_residuals k j
    unfold ResidualOK at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  rw [abs_le] at hr ⊢
  split_ifs at hr ⊢ <;> constructor <;> linarith only [hf,hr]

theorem real_action (k : Option Col) (x v : Site → V) {d : ℝ}
    (hx : ∀ j, |diff (flat x) j| ≤ 10^15)
    (tangent : ∀ i, inner3 (x i) (v i) = 0) (gauge : Aligned x v)
    (hd : 0 ≤ d) (hv : ∑ j, flat v j^2 = d^2) :
    |(∑ e, alpha k e * variation x v e) +
      (∑ j, if k=some j then flat v j else 0)| ≤ d/10^9 := by
  have pt (j : Col) :
      |force (mReal k) (flat x) j*flat v j/10^20 +
        (if k=some j then flat v j else 0)| ≤ d/10^13 := by
    have h := mul_le_mul (close_forces (flat x) hx k j) (coord_le hd hv j)
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul,abs_le] at h
    split_ifs at h ⊢ <;> rw [abs_le] <;> constructor <;> linarith only [h]
  have H := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (s:=univ) (fun j _ => pt j))
  rw [sum_add_distrib,← divide_sum,force_action (mReal k) x v tangent gauge,
    sum_const,card_univ,col_card,nsmul_eq_mul] at H
  have id : (∑ e, alpha k e * variation x v e) =
      (∑ e, mReal k e.val * variation x v e)/10^20 := by
    rw [divide_sum]
    apply sum_congr rfl
    intro e _
    unfold alpha; ring
  rw [id]
  exact H.trans (by norm_num; linarith)

end Tammes23.Example
