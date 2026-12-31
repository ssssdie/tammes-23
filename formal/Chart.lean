import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Stereographic chart and the marked disk: algebraic identities

Coordinates in this file are real numbers; there is no floating-point model.
The two endpoints used to fix the frame are the north pole and (σ,0,c).
-/

noncomputable section
namespace Tammes23

abbrev P := ℝ × ℝ
abbrev V := ℝ × ℝ × ℝ

def rad (p : P) : ℝ := p.1 ^ 2 + p.2 ^ 2
def ell (p : P) : ℝ := 1 + rad p
def dsq (p q : P) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
def inner3 (p q : V) : ℝ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2
def chord (p q : V) : ℝ :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2
def stereo (p : P) : V :=
  (2 * p.1 / ell p, 2 * p.2 / ell p, (rad p - 1) / ell p)
def project (p : V) : P := (p.1 / (1-p.2.2), p.2.1 / (1-p.2.2))
def score (k : ℝ) (p q : P) : ℝ := k * ell p * ell q - dsq p q

theorem ell_ge_one (p : P) : 1 ≤ ell p := by
  unfold ell rad
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem ell_pos (p : P) : 0 < ell p := by linarith [ell_ge_one p]

theorem stereo_unit (p : P) : inner3 (stereo p) (stereo p) = 1 := by
  have h := ell_pos p
  simp only [stereo, inner3]
  field_simp
  unfold ell rad
  ring

theorem stereo_project (p : V) (hu : inner3 p p = 1) (hz : p.2.2 < 1) :
    stereo (project p) = p := by
  have hp : 0 < 1-p.2.2 := by linarith
  have h : ell (project p) = 2/(1-p.2.2) := by
    simp only [ell, rad, project]
    field_simp
    simp only [inner3] at hu
    nlinarith
  have h' : rad (project p) = 2/(1-p.2.2) - 1 := by unfold ell at h; linarith
  apply Prod.ext
  · simp only [stereo, h]
    simp only [project]
    field_simp
  apply Prod.ext
  · simp only [stereo, h]
    simp only [project]
    field_simp
  · simp only [stereo, h, h']
    field_simp
    ring

theorem dot_formula (p q : P) :
    (1 - inner3 (stereo p) (stereo q)) * (ell p * ell q) = 2 * dsq p q := by
  have hp := ell_pos p
  have hq := ell_pos q
  simp only [stereo, inner3]
  field_simp
  unfold ell rad dsq
  ring

theorem chord_bound (p q : P) : chord (stereo p) (stereo q) ≤ 4 * dsq p q := by
  have identity : ∀ a b : V,
      chord a b = inner3 a a + inner3 b b - 2 * inner3 a b := by
    intro a b
    unfold chord inner3
    ring
  rw [identity, stereo_unit, stereo_unit]
  have h := dot_formula p q
  have h₁ : 1 ≤ ell p * ell q := one_le_mul_of_one_le_of_one_le (ell_ge_one p) (ell_ge_one q)
  have h₂ : 0 ≤ dsq p q := by unfold dsq; positivity
  have h₃ : 0 ≤ 1 - inner3 (stereo p) (stereo q) := by
    by_contra! hneg
    have := mul_neg_of_neg_of_pos hneg (mul_pos (ell_pos p) (ell_pos q))
    linarith
  nlinarith [mul_nonneg h₃ (sub_nonneg.mpr h₁)]

theorem chart_separation {c : ℝ} (p q : P) :
    inner3 (stereo p) (stereo q) ≤ c ↔ score ((1-c)/2) p q ≤ 0 := by
  have h := dot_formula p q
  have h' := mul_pos (ell_pos p) (ell_pos q)
  rw [← mul_le_mul_iff_left₀ h']
  unfold score
  constructor <;> intro hh <;> linarith

theorem disk_test (p : P) {c : ℝ} (hc : c < 1) :
    inner3 (0,0,1) (stereo p) ≤ c ↔ rad p ≤ (1+c)/(1-c) := by
  have h : 0 < 1-c := by linarith
  simp only [inner3, stereo, zero_mul, one_mul, zero_add]
  rw [div_le_iff₀ (ell_pos p), le_div_iff₀ h]
  unfold ell
  constructor <;> intro hh <;> linarith

theorem wall_test (p : P) {c σ : ℝ} (hσ : 0 < σ) :
    inner3 (σ,0,c) (stereo p) ≤ c ↔ p.1 ≤ c / σ := by
  have h := ell_pos p
  simp only [inner3, stereo, zero_mul, add_zero]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ h, le_div_iff₀ hσ]
  unfold ell
  constructor <;> intro hh <;> linarith

theorem score_monotone {k k' : ℝ} (h : k' ≤ k) (p q : P) :
    score k' p q ≤ score k p q := by
  unfold score
  linarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (ell_pos p).le) (ell_pos q).le]

theorem disk_curvature {c k : ℝ} (hc : c < 1) (hk : k ≤ (1-c)/2)
    {t : P} (ht : rad t ≤ (1+c)/(1-c)) : k * ell t ≤ 1 := by
  have h := (le_div_iff₀ (by linarith : 0 < 1-c)).mp ht
  have h' := mul_le_mul_of_nonneg_right hk (ell_pos t).le
  unfold ell at *
  linarith

theorem circle_reverse {x y a b u v r : ℝ}
    (hx : a ≤ x) (hx' : x ≤ b) (hy : u ≤ y) (hy' : y ≤ v) (hr : x^2+y^2 = r) :
    r - ((a+b)*x-a*b) - ((u+v)*y-u*v) ≤ 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]

theorem tangent_test {p z : P} {r : ℝ} (hp : rad p ≤ r) :
    2 * (p.1*z.1+p.2*z.2) - rad z - r ≤ 0 := by
  unfold rad at *
  nlinarith [sq_nonneg (p.1-z.1), sq_nonneg (p.2-z.2)]

end Tammes23
