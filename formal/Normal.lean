import Growth

/-!
# Lifting a stress simplex to the normal cone of the full optimal set

A fixed nonnegative multiplier adds an affine functional to the square
of the core norm. We prove the reduction to the simplex, the one- and
two-support quadratic bounds, and the passage from the preliminary
repair to the sharper bound. The identification of the normal cone and
the numerical vertex tests are separate parts of the proof.
-/

noncomputable section
open Finset
namespace Tammes23

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_square_mix {m : ι → ℝ} {v : ι → W} {z : W}
    (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (h : ∑ i, m i • v i = z) :
    ‖z‖^2 ≤ ∑ i, m i * ‖v i‖^2 := by
  have hnorm : ‖z‖ ≤ ∑ i, m i * ‖v i‖ := by
    calc
      ‖z‖ = ‖∑ i, m i • v i‖ := congrArg norm h.symm
      _ ≤ ∑ i, ‖m i • v i‖ := norm_sum_le _ _
      _ = ∑ i, m i * ‖v i‖ := sum_congr rfl fun i _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h0 i)]
  have step (i : ι) : (m i*‖v i‖)*(2*‖z‖)-m i*‖z‖^2 ≤ m i*‖v i‖^2 := by
    nlinarith only [mul_nonneg (h0 i) (sq_nonneg (‖v i‖-‖z‖))]
  have ht := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [sum_sub_distrib,← sum_mul,← sum_mul,h1] at ht
  nlinarith [mul_le_mul_of_nonneg_right hnorm (norm_nonneg z)]

theorem lifted_simplex {m : ι → ℝ} {v : ι → W} {z : W}
    (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (h : ∑ i, m i • v i = z)
    (L : W →ₗ[ℝ] ℝ) {d q bound : ℝ} (dual : q ≤ L z+d)
    (tests : ∀ i, ‖v i‖^2+L (v i)+d ≤ bound) : ‖z‖^2+q ≤ bound := by
  have hn := norm_square_mix h0 h1 h
  have heq : ∑ i, m i*L (v i) = L z := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L h
  have ht := avg_le h0 tests
  simp only [mul_add,sum_add_distrib,heq,avg_const h1] at ht
  linarith

theorem lifted_stress [DecidableEq ι] {w : ι → ℝ} (hw : ∑ i, w i = 1)
    (hp : ∀ i, 0 < w i) (A : W →ₗ[ℝ] (ι → ℝ)) (T : (ι → ℝ) →ₗ[ℝ] W)
    (leftInv : ∀ v, T (A v) = v) (stress : ∀ v, ∑ i, w i * A v i = 0)
    (L : W →ₗ[ℝ] ℝ) {d q bound : ℝ} (v : W)
    (cap : ∀ i, A v i ≤ 1) (dual : q ≤ L v+d)
    (tests : ∀ i, ‖T (direction w i)‖^2+L (T (direction w i))+d ≤ bound) :
    ‖v‖^2+q ≤ bound := by
  have h0 (i : ι) : 0 ≤ slackWt w (A v) 1 i :=
    mul_nonneg (hp i).le (sub_nonneg.mpr (cap i))
  have rep : (∑ i, slackWt w (A v) 1 i • T (direction w i)) = v := by
    simpa only [map_sum,map_smul,leftInv] using congrArg T (decompose hw hp (stress v) 1)
  exact lifted_simplex h0 (mass hw (stress v) 1) rep L dual tests

theorem normal_dual {x v b : ι → ℝ} (hs : ∀ i, 0 ≤ x i) (h : ∀ i, v i ≤ b i) :
    ∑ i, x i*v i ≤ 2*(∑ i, x i*b i) - ∑ i, x i*v i := by
  linarith [avg_le hs h]

def quad (g t h x y : ℝ) : ℝ := g*x^2+2*t*x*y+h*y^2

theorem quadratic_nonneg {g t h : ℝ} (hg : 0 < g) (hd : 0 ≤ g*h-t^2) (x y : ℝ) :
    0 ≤ quad g t h x y := by
  have eq : g*quad g t h x y = (g*x+t*y)^2+(g*h-t^2)*y^2 := by unfold quad; ring
  exact nonneg_of_mul_nonneg_right (eq.symm ▸ add_nonneg (sq_nonneg _) (mul_nonneg hd
    (sq_nonneg y)) : 0 ≤ g*quad g t h x y) hg

theorem two_support_bound {g t h x y a b r s : ℝ} (hg : 0 < g) (hd : 0 ≤ g*h-t^2)
    (hr : g*a+t*b=r) (hs : t*a+h*b=s) :
    2*(x*r+y*s)-quad g t h x y ≤ a*r+b*s := by
  rw [← hr,← hs]
  have hx := quadratic_nonneg hg hd (x-a) (y-b)
  unfold quad at *
  linarith

theorem one_support_bound {g x b : ℝ} (hg : 0 < g) (hx : 0 ≤ x) :
    2*x*b-g*x^2 ≤ (max 0 b)^2/g := by
  rw [le_div_iff₀ hg]
  have fac := mul_nonneg (mul_nonneg hg.le hx) (sub_nonneg.mpr (le_max_right 0 b))
  nlinarith only [fac,sq_nonneg (g*x-max 0 b)]

theorem drop_support {g t h x y r s : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hr : r ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(x*r+y*s)-quad g t h x y ≤ 2*y*s-h*y^2 := by
  unfold quad
  linarith [mul_nonpos_of_nonneg_of_nonpos hx hr, mul_nonneg hg (sq_nonneg x),
    mul_nonneg ht (mul_nonneg hx hy)]

theorem conormal_sum {g t x y d : ℝ} (h : 1/121 ≤ (g+t)/2) (ht : t ≤ g)
    (hd : 0 ≤ d) (hs : quad g t g x y ≤ d^2) : x+y ≤ 11*d := by
  unfold quad at hs
  have h1 := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (x-y))
  have h2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x+y))
  by_contra! hbad
  have hsq := sq_lt_sq' (by linarith : -(x+y) < 11*d) hbad
  linarith

def fullBarrier (d : ℝ) : ℝ := d*((99999999/10^8)/(9048044/1000)-(8615/10^4)*d)

theorem sharpen_distance {d η γ c : ℝ} (hd : 0 ≤ d) (coarse : d ≤ 121000*η)
    (hb : η ≤ budget) (hg : 1/(9048044/1000) ≤ γ) (hc : c ≤ 723/1000)
    (growth_est : growth γ c d ≤ η) :
    d < small ∧ d ≤ 9070*η := by
  have hu : d ≤ 4/10^6 := by unfold budget at hb; linarith
  have hs : 99999999/10^8 ≤ Real.sqrt (1-d^2/4) := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hg hd) hs
    (by norm_num : (0:ℝ) ≤ 99999999/10^8) (mul_nonneg (by linarith) hd)
  have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg d)
  have hq : fullBarrier d ≤ η := by unfold fullBarrier growth at *; linarith
  have hn : d < small := by
    by_contra! h
    have h3 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)
    unfold fullBarrier at hq; unfold small at h h3; unfold budget at hb
    linarith only [h, h3, hq, hb]
  refine ⟨hn,?_⟩
  have h4 := mul_nonneg hd (sub_nonneg.mpr hn.le)
  unfold fullBarrier at hq; unfold small at h4
  linarith

theorem nearest_unique {r d : ℝ} (hd : d ≤ small)
    (chord_bound : r^2/2 ≤ 80*d*r^2) : r = 0 := by
  have h := mul_le_mul_of_nonneg_right hd (sq_nonneg r)
  unfold small at h
  nlinarith

end Tammes23
