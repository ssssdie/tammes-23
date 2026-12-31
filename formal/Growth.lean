import Barrier
import Stress

/-!
# From the one-sided infinitesimal estimate to nonlinear growth

The frame is fixed. The stress input is a bound on the actual tangential
velocity, in this frame; the minimization over rotations is separate.
-/

noncomputable section
namespace Tammes23
open Finset

def proj (x y : V) : V :=
  (y.1-x.1+chord x y/2*x.1, y.2.1-x.2.1+chord x y/2*x.2.1,
   y.2.2-x.2.2+chord x y/2*x.2.2)

def sq3 (x : V) : ℝ := inner3 x x

theorem chord_nonneg (x y : V) : 0 ≤ chord x y := by unfold chord; positivity

theorem unit_dot {x y : V} (hx : sq3 x = 1) (hy : sq3 y = 1) :
    inner3 x y = 1 - chord x y/2 := by
  unfold sq3 inner3 at hx hy
  unfold inner3 chord
  nlinarith

theorem proj_perp {x y : V} (hx : sq3 x = 1) (hy : sq3 y = 1) :
    inner3 x (proj x y) = 0 := by
  have id : inner3 x (proj x y) = inner3 x y - sq3 x + chord x y/2 * sq3 x := by
    simp only [inner3, sq3, proj]
    ring
  rw [id, unit_dot hx hy, hx]
  ring

theorem proj_sq {x y : V} (hx : sq3 x = 1) (hy : sq3 y = 1) :
    sq3 (proj x y) = chord x y - (chord x y)^2/4 := by
  have id : sq3 (proj x y) = sq3 y + (chord x y / 2 - 1)^2 * sq3 x +
      2*(chord x y / 2 - 1)*inner3 x y := by
    simp only [sq3, inner3, proj]
    ring
  rw [id, unit_dot hx hy, hx, hy]
  ring

theorem edge_growth {a b x y : V} {c : ℝ} (hc : inner3 a b = c) :
    inner3 a (proj b y) + inner3 b (proj a x) - ((1+c)/2)*(chord a x + chord b y)
      ≤ inner3 x y - c := by
  have id : (inner3 x y - c) -
      (inner3 a (proj b y) + inner3 b (proj a x) - ((1+c)/2)*(chord a x + chord b y)) =
      ((x.1-a.1+y.1-b.1)^2+(x.2.1-a.2.1+y.2.1-b.2.1)^2+
       (x.2.2-a.2.2+y.2.2-b.2.2)^2)/2 := by
    rw [← hc]
    simp only [inner3, proj, chord]
    ring
  apply sub_nonneg.mp
  rw [id]
  positivity

variable {ι : Type*} [Fintype ι] {X Y : ι → V} {D : ℝ}

def speed2 (X Y : ι → V) : ℝ := ∑ i, sq3 (proj (X i) (Y i))

theorem speed_lower (hX : ∀ i, sq3 (X i) = 1) (hY : ∀ i, sq3 (Y i) = 1)
    (hD : ∑ i, chord (X i) (Y i) = D^2) :
    D^2*(1-D^2/4) ≤ speed2 X Y := by
  have pt (i : ι) : chord (X i) (Y i) * (1-D^2/4) ≤ sq3 (proj (X i) (Y i)) := by
    have low : chord (X i) (Y i) ≤ ∑ j, chord (X j) (Y j) :=
      single_le_sum (f:=fun j => chord (X j) (Y j)) (fun _ _ => chord_nonneg _ _) (mem_univ i)
    rw [hD] at low
    rw [proj_sq (hX i) (hY i)]
    nlinarith [mul_le_mul_of_nonneg_left low (chord_nonneg (X i) (Y i))]
  have hi := sum_le_sum (s:=univ) fun i _ => pt i
  rw [← sum_mul, hD] at hi
  exact hi

theorem two_chords (hD : ∑ i, chord (X i) (Y i) = D^2) {i j : ι} (hne : i ≠ j) :
    chord (X i) (Y i) + chord (X j) (Y j) ≤ D^2 := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun l => chord (X l) (Y l))
    (subset_univ ({i,j} : Finset ι)) (fun _ _ _ => chord_nonneg _ _)
  simpa [hD,hne] using h

theorem nonlinear_growth (hX : ∀ i, sq3 (X i) = 1) (hY : ∀ i, sq3 (Y i) = 1)
    (hD : ∑ i, chord (X i) (Y i) = D^2) (h0 : 0 ≤ D)
    {γ c m : ℝ} (hg : 0 ≤ γ) (hc : 0 ≤ c)
    (hy : ∀ i j, i ≠ j → inner3 (Y i) (Y j) ≤ m)
    (firstVariation : ∀ B : ℝ, (∀ i j, i ≠ j → inner3 (X i) (X j) = c →
       inner3 (X i) (proj (X j) (Y j)) + inner3 (X j) (proj (X i) (Y i)) ≤ B) →
      γ * Real.sqrt (speed2 X Y) ≤ B) :
    growth γ c D ≤ m-c := by
  have cap : γ * Real.sqrt (speed2 X Y) ≤ m-c+((1+c)/2)*D^2 := by
    apply firstVariation
    intro i j hne h
    have hsum := mul_le_mul_of_nonneg_left (two_chords hD hne)
      (show 0 ≤ (1+c)/2 by positivity)
    linarith [hy i j hne, edge_growth (x:=Y i) (y:=Y j) h]
  have hs := Real.sqrt_le_sqrt (speed_lower hX hY hD)
  rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq h0] at hs
  unfold growth
  linarith [mul_le_mul_of_nonneg_left hs hg]

end Tammes23
