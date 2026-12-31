import Frames

/-! # The first-order condition at a closest frame

A rational one-parameter family of rotations supplies every direction.
The scalar test is exact, including for a singular data matrix; there
is no simplicity assumption on the closest frame or a singular value.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxHeartbeats 2800000

def den (u : V) (t : ℝ) := 1+t^2*sq3 u
def spin (u : V) (t : ℝ) (y : V) :=
  (den u t)⁻¹ • ((1-t^2*sq3 u) • y - (2*t) • turn u y + (2*t^2*inner3 u y) • u)

theorem positive_den (u : V) (t : ℝ) : 0 < den u t := by
  have h : 0 ≤ sq3 u := by
    unfold sq3 inner3
    nlinarith [sq_nonneg u.1,sq_nonneg u.2.1,sq_nonneg u.2.2]
  unfold den; positivity

theorem dot_addL (x y z : V) : inner3 (x+y) z = inner3 x z + inner3 y z := by
  simp only [inner3,Prod.fst_add,Prod.snd_add]; ring

theorem dot_subL (x y z : V) : inner3 (x-y) z = inner3 x z - inner3 y z := by
  simp only [inner3,Prod.fst_sub,Prod.snd_sub]; ring

theorem dot_mulL (t : ℝ) (x y : V) : inner3 (t • x) y = t*inner3 x y := by
  simp only [inner3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem dot_addR (x y z : V) : inner3 x (y+z) = inner3 x y + inner3 x z := by
  rw [swap_pair,dot_addL,swap_pair y,swap_pair z]

theorem dot_subR (x y z : V) : inner3 x (y-z) = inner3 x y - inner3 x z := by
  rw [swap_pair,dot_subL,swap_pair y,swap_pair z]

theorem dot_mulR (t : ℝ) (x y : V) : inner3 x (t • y) = t*inner3 x y := by
  rw [swap_pair,dot_mulL,swap_pair y]

theorem skew (u x y : V) : inner3 x (turn u y) = -inner3 (turn u x) y := by
  simp only [inner3,turn]; ring

theorem skew_zero (u y : V) : inner3 (turn u y) u = 0 := by
  simp only [inner3,turn]; ring

theorem skew_zero' (u y : V) : inner3 u (turn u y) = 0 := by rw [swap_pair,skew_zero]

theorem cross_pair (u x y : V) :
    inner3 (turn u x) (turn u y) = sq3 u * inner3 x y - inner3 u x * inner3 u y := by
  simp only [sq3,inner3,turn]; ring

theorem spin_dot (u : V) (t : ℝ) (x y : V) :
    inner3 (spin u t x) (spin u t y) = inner3 x y := by
  have h := (positive_den u t).ne'
  simp only [spin,dot_mulL,dot_mulR,dot_addL,dot_addR,dot_subL,dot_subR]
  rw [cross_pair,skew_zero,skew_zero',skew,swap_pair x u]
  field_simp
  unfold den sq3
  ring

theorem turn_add (u x y : V) : turn u (x+y) = turn u x + turn u y := by
  ext <;> simp only [turn,Prod.fst_add,Prod.snd_add] <;> ring

theorem turn_mul (u x : V) (a : ℝ) : turn u (a • x) = a • turn u x := by
  ext <;> simp only [turn,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem spin_add (u x y : V) (t : ℝ) : spin u t (x+y) = spin u t x + spin u t y := by
  simp only [spin,turn_add,dot_addR,mul_add,add_smul,smul_add,smul_sub]
  abel

theorem spin_mul (u x : V) (t a : ℝ) : spin u t (a • x) = a • spin u t x := by
  simp only [spin,turn_mul,dot_mulR,smul_add,smul_sub,smul_smul]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> ring

def spinFrame (u : V) (t : ℝ) (R : Frame) (k : Axis) := spin u t (R k)

theorem spin_mem {R : Frame} (hr : R ∈ frames) (u : V) (t : ℝ) :
    spinFrame u t R ∈ frames := by
  intro i j
  unfold spinFrame
  rw [spin_dot]
  exact hr i j

theorem spin_act (u : V) (t : ℝ) (R : Frame) (y : V) :
    act (spinFrame u t R) y = spin u t (act R y) := by
  simp only [act,spin_add,spin_mul,spinFrame]

def transverse (u x y : V) := sq3 u*inner3 x y - inner3 u x*inner3 u y

theorem spin_change (u : V) (t : ℝ) (x y : V) :
    den u t*(chord x (spin u t y)-chord x y) =
    4*t^2*transverse u x y - 4*t*inner3 (turn u x) y := by
  have id (a b : V) : chord a b = inner3 a a + inner3 b b - 2*inner3 a b := by
    unfold chord inner3; ring
  rw [id,id,spin_dot]
  simp only [spin,dot_mulR,dot_subR,dot_addR,skew,transverse]
  rw [swap_pair x u]
  have h := (positive_den u t).ne'
  field_simp
  unfold den
  ring

theorem slope_zero {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ 4*t^2*a-4*t*b) : b = 0 := by
  have hpos : 0 < a+1 := by linarith [h 1,h (-1)]
  have hh := h (b/(a+1))
  field_simp at hh
  nlinarith [sq_nonneg b]

theorem aligned_at_min (x y : Site → V) {R : Frame} (hr : R ∈ frames)
    (least : ∀ Q ∈ frames, cost x y R ≤ cost x y Q) : Aligned x (orient R y) := by
  intro u
  apply slope_zero (a:=∑ i, transverse u (x i) (orient R y i))
  intro t
  have le := pow_le_pow_left₀ (show 0 ≤ cost x y R from Real.sqrt_nonneg _)
    (least _ (spin_mem hr u t)) 2
  unfold cost at le
  rw [← radius_sq,← radius_sq] at le
  have nonneg := mul_nonneg (positive_den u t).le (sub_nonneg.mpr le)
  rw [← sum_sub_distrib,mul_sum] at nonneg
  simp only [orient,spin_act,spin_change,sum_sub_distrib,← mul_sum] at nonneg
  exact nonneg

end Tammes23.Example
