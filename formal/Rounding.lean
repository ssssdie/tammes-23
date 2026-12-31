import Interpolation

/-!
# The integer lower bound for each pair score

Operations in this file use unbounded integers. Division by a positive
integer is floor division, including for negative operands. The bound is
proved for both orientations of the correction and after the LP shift.
-/

noncomputable section
namespace Tammes23
namespace Grid

abbrev Pt := ℤ × ℤ
def liftPt (m : ℤ) (v : Pt) : P := ((v.1:ℝ)/m, (v.2:ℝ)/m)
def energy (m : ℤ) (v : Pt) : ℤ := m^2 + v.1^2 + v.2^2
def dist2 (v w : Pt) : ℤ := (v.1-w.1)^2 + (v.2-w.2)^2
def first (K S m : ℤ) (v : Pt) : ℤ := K * energy m v / S
def pair (K S m : ℤ) (v w : Pt) : ℤ :=
  first K S m v * energy m w / m^2 - dist2 v w
def penalty (K S m : ℤ) (v a b : Pt) : ℤ :=
  -((-max 0 (first K S m v + 1 - m^2) * dist2 a b) / (4*m^2))

theorem floor_bound (x : ℤ) {d : ℤ} (hd : 0 < d) :
    ((x / d : ℤ) : ℝ) ≤ (x:ℝ)/d ∧ (x:ℝ)/d < ((x / d : ℤ) : ℝ)+1 := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ h]
    exact_mod_cast Int.ediv_mul_le x hd.ne'
  · rw [div_lt_iff₀ h]
    exact_mod_cast Int.lt_ediv_add_one_mul_self x hd

variable {K S m : ℤ}

theorem energy_scale (hm : 0 < m) (v : Pt) :
    (energy m v : ℝ) = (m:ℝ)^2 * ell (liftPt m v) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  simp only [energy, liftPt, ell, rad]
  push_cast
  field_simp
  ring

theorem dist_scale (hm : 0 < m) (v w : Pt) :
    (dist2 v w : ℝ) = (m:ℝ)^2 * dsq (liftPt m v) (liftPt m w) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  simp only [dist2, liftPt, dsq]
  push_cast
  field_simp

theorem first_bounds (hS : 0 < S) (hm : 0 < m) (v : Pt) :
    (first K S m v : ℝ) ≤ (m:ℝ)^2 * ((K:ℝ)/S * ell (liftPt m v)) ∧
    (m:ℝ)^2 * ((K:ℝ)/S * ell (liftPt m v)) < (first K S m v : ℝ)+1 := by
  have h := floor_bound (K * energy m v) hS
  have eq : ((K * energy m v : ℤ):ℝ)/S =
      (m:ℝ)^2 * ((K:ℝ)/S * ell (liftPt m v)) := by
    rw [Int.cast_mul, energy_scale hm]
    ring
  rwa [eq] at h

theorem pair_floor (hS : 0 < S) (hm : 0 < m) (v w : Pt) :
    (pair K S m v w : ℝ) ≤
    (m:ℝ)^2 * score ((K:ℝ)/S) (liftPt m v) (liftPt m w) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  have hf := (floor_bound (first K S m v * energy m w) (by positivity : 0 < m^2)).1
  rw [Int.cast_mul, energy_scale hm, Int.cast_pow] at hf
  have eq : (first K S m v : ℝ)*((m:ℝ)^2*ell (liftPt m w))/(m:ℝ)^2 =
      (first K S m v : ℝ)*ell (liftPt m w) := by field_simp
  rw [eq] at hf
  have hbig := mul_le_mul_of_nonneg_right (first_bounds (K:=K) hS hm v).1
    (ell_pos (liftPt m w)).le
  unfold pair score
  rw [Int.cast_sub, dist_scale hm]
  linarith

theorem penalty_ceil (hS : 0 < S) (hm : 0 < m) (v a b : Pt) :
    (m:ℝ)^2 * correction ((K:ℝ)/S) (liftPt m v) (dsq (liftPt m a) (liftPt m b))
      ≤ (penalty K S m v a b : ℝ) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  let excess := max 0 (first K S m v + 1 - m^2)
  have hp := (floor_bound (-excess * dist2 a b) (by positivity : 0 < 4*m^2)).1
  rw [Int.cast_mul, Int.cast_neg, dist_scale hm, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat] at hp
  have eq : -(excess:ℝ)*((m:ℝ)^2*dsq (liftPt m a) (liftPt m b))/(4*(m:ℝ)^2) =
      -(excess:ℝ)*(dsq (liftPt m a) (liftPt m b)/4) := by field_simp
  rw [eq] at hp
  have he : (m:ℝ)^2 * max 0 ((K:ℝ)/S*ell (liftPt m v)-1) ≤ (excess:ℝ) := by
    unfold excess
    rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero, Int.cast_max, Int.cast_zero,
      Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_pow]
    exact max_le_max le_rfl (by linarith [(first_bounds (K:=K) hS hm v).2])
  have hmul := mul_le_mul_of_nonneg_right he
    (div_nonneg (sqdist_nonneg (liftPt m a) (liftPt m b)) (by norm_num : (0:ℝ) ≤ 4))
  unfold correction penalty
  rw [Int.cast_neg, ← mul_assoc]
  exact le_trans hmul (by change _ ≤ -(((-excess * dist2 a b / (4*m^2) : ℤ) : ℝ)); linarith)

theorem forward (hS : 0 < S) (hm : 0 < m) (v w a b : Pt) :
    ((pair K S m v w - penalty K S m v a b : ℤ) : ℝ) ≤ (m:ℝ)^2 *
      (score ((K:ℝ)/S) (liftPt m v) (liftPt m w) -
       correction ((K:ℝ)/S) (liftPt m v) (dsq (liftPt m a) (liftPt m b))) := by
  rw [Int.cast_sub, mul_sub]
  exact sub_le_sub (pair_floor hS hm v w) (penalty_ceil hS hm v a b)

theorem reverse (hS : 0 < S) (hm : 0 < m) (v w a b : Pt) :
    ((pair K S m v w - penalty K S m w a b : ℤ) : ℝ) ≤ (m:ℝ)^2 *
      (score ((K:ℝ)/S) (liftPt m w) (liftPt m v) -
       correction ((K:ℝ)/S) (liftPt m w) (dsq (liftPt m a) (liftPt m b))) := by
  rw [Int.cast_sub, mul_sub, score_comm]
  exact sub_le_sub (pair_floor hS hm v w) (penalty_ceil hS hm w a b)

theorem row_shift {z : ℤ} {target : ℝ} (h : (z:ℝ) ≤ target) :
    (4096:ℝ) * ((z/4096 : ℤ) : ℝ) ≤ target := by
  have hf := (floor_bound z (by norm_num : (0:ℤ) < 4096)).1
  rw [Int.cast_ofNat] at hf
  linarith

end Grid
end Tammes23
