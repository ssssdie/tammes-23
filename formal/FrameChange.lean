import CapNormal

/-! # Bounding a change of frame using three columns of the core -/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Frame frames act isometry dot_subL dot_subR dot_mulL dot_mulR dot_addL
  dot_addR swap_pair turn nz_length)
set_option maxHeartbeats 3300000
set_option maxRecDepth 5600

def change (R Q : Frame) (v : V) := act Q v-act R v
def adjChange (R Q : Frame) (v : V) := act (transpose Q) v-act (transpose R) v

theorem adj_change (R Q : Frame) (v w : V) :
    inner3 (change R Q v) w = inner3 v (adjChange R Q w) := by
  rw [change,adjChange,dot_subL,dot_subR,transposed,transposed]

theorem len_turn {a b : V} (u : sq3 a=1) (v : sq3 b=1) : len (turn a b) ≤ 1 := by
  rw [len_bound zero_le_one,sq3,Example.cross_pair,u,show inner3 b b=1 from v]
  nlinarith only [sq_nonneg (inner3 a b)]

theorem det_large {X : Site → V} (hx : Located X) : 3/5 < detX X := by
  have v : Sat detB (detX X) :=
    (located_sites hx 5).dot ((located_sites hx 16).cross (located_sites hx 9))
  have a : Sat ⟨6*10^49,0⟩ (3/5) := by norm_num [Sat,den]
  exact a.lt v (by decide +kernel)

variable {X : Site → V} {R Q : Frame} {d : ℝ}

def ShiftBound (X : Site → V) (R Q : Frame) (d : ℝ) :=
  ∀ i, len (change R Q (X i)) ≤ d

theorem change_le (hx : Located X) (unit : Example.UnitTuple X) (hd : 0≤d)
    (h : ShiftBound X R Q d) (v : V) : len (change R Q v) ≤ 5*d*len v := by
  let z := change R Q v
  have e := frame_identity (X 5) (X 16) (X 9) v (adjChange R Q z)
  rw [← adj_change,← adj_change,← adj_change,← adj_change] at e
  have bound (i j k : Site) :
      inner3 (change R Q (X i)) z * inner3 v (turn (X j) (X k)) ≤
        (d*len z)*len v := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    have a := (abs_dot3 _ z).trans (mul_le_mul_of_nonneg_right (h i) (len_nonneg _))
    have b := (abs_dot3 v _).trans (mul_le_mul_of_nonneg_left
      (len_turn (unit j) (unit k)) (len_nonneg v))
    rw [mul_one] at b
    exact mul_le_mul a b (abs_nonneg _) (mul_nonneg hd (len_nonneg _))
  change detX X * sq3 z = _ at e
  rw [← len_sq] at e
  have h0 := len_nonneg z
  have upper : 3/5*len z^2 ≤ 3*(d*len z)*len v := by
    linarith only [e,bound 5 16 9,bound 16 9 5,bound 9 5 16,
      mul_le_mul_of_nonneg_right (det_large hx).le (sq_nonneg (len z))]
  rcases h0.eq_or_lt with eq|lt
  · change len z ≤ _
    rw [← eq]
    exact mul_nonneg (by linarith) (len_nonneg _)
  apply le_of_mul_le_mul_right _ lt
  change len z*len z ≤ _
  linarith only [upper]

def axisChange (R Q : Frame) : V :=
  (inner3 (R 2) (Q 1) - inner3 (R 1) (Q 2),
   inner3 (R 0) (Q 2) - inner3 (R 2) (Q 0),
   inner3 (R 1) (Q 0) - inner3 (R 0) (Q 1))

theorem skew_action (R Q : Frame) (x z : V) :
    inner3 (act R z) (act Q x) - inner3 (act R x) (act Q z) =
    inner3 (turn (axisChange R Q) x) z := by
  rw [Example.expand_left,Example.expand_left x (act Q z) R]
  simp only [Example.expand_right,axisChange,turn]
  change _ = _ * z.1 + _ * z.2.1 + _ * z.2.2
  ring

theorem change_identity (hr : R ∈ frames) (hq : Q ∈ frames) (x z : V) :
    2*inner3 (act R z) (change R Q x) =
    inner3 (turn (axisChange R Q) x) z - inner3 (change R Q x) (change R Q z) := by
  rw [← skew_action]
  simp only [change,dot_subL,dot_subR,isometry hq,isometry hr]
  rw [swap_pair z x,swap_pair (act Q x) (act R z)]
  ring

theorem change_small (hx : Located X) (unit : Example.UnitTuple X) (hd : 0≤d)
    (h : ShiftBound X R Q d) (hr : R ∈ frames) (hq : Q ∈ frames)
    {x z : V} (hu : sq3 x=1) (hz : len z ≤ 4/10^6) :
    2*inner3 (act R z) (change R Q x) ≤
    inner3 (turn (axisChange R Q) x) z + d^2/10000 := by
  rw [change_identity hr hq]
  have a := change_le hx unit hd h x
  rw [len_unit hu,mul_one] at a
  have b := (change_le hx unit hd h z).trans
    (mul_le_mul_of_nonneg_left hz (by linarith only [hd]))
  have le := mul_le_mul a b (len_nonneg _) (by linarith only [hd])
  linarith only [le,(abs_le.mp (abs_dot3 (change R Q x) (change R Q z))).1]

end Tammes23.Chamber
