import ChordBounds

/-! # Quadratically small inward correction of a chord

A fixed short step from v to w in the chamber, followed by mixing
with an interior point and normalizing, is feasible. Its distance
from the unnormalized short step is bounded by a constant times
the squared end-to-end distance. We need no general KKT theorem.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site dot_subL dot_subR dot_mulL dot_mulR dot_addL dot_addR swap_pair)
set_option maxHeartbeats 2700000
set_option maxRecDepth 5400

def portion : ℝ := 1/1000
def blendRate (x y : V) := portion*chord x y / (19/10^6)
def arc (x y : V) := blend portion x y
def movedPoint (x y : V) := blend (blendRate x y) (arc x y) safePoint

theorem portion_ok : 0 < portion ∧ portion ≤ 1 := by norm_num [portion]

theorem blend_eval (a x y : V) (t : ℝ) :
    inner3 a (blend t x y) = (1-t)*inner3 a x+t*inner3 a y := by
  rw [blend_vec,dot_addR,dot_mulR,dot_subR];ring

theorem blend_general {x y : V} (hy : sq3 y=1) (t : ℝ) :
    1-sq3 (blend t x y) = (1-t)*(1-sq3 x)+t*(1-t)*chord x y := by
  have e : sq3 (blend t x y) =
      (1-t)*sq3 x+t*sq3 y-t*(1-t)*chord x y := by
    simp only [sq3,blend,inner3,chord]
    ring
  rw [e,hy];ring

theorem blend_small {x y p : V} {t r : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (u : len (p-x) ≤ r) (v : len (p-y) ≤ r) : len (p-blend t x y) ≤ r := by
  have h : p-blend t x y = (1-t) • (p-x) + t • (p-y) := by
    rw [blend_vec,sub_smul,one_smul,smul_sub,smul_sub,smul_sub]
    abel
  rw [h]
  apply (len_add _ _).trans
  rw [len_scale (sub_nonneg.mpr hi),len_scale lo]
  linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left v lo]

variable {X : Site → V} {x y : V} {c : ℝ}

theorem chamber_tiny (hx : Located X) (hc : c ≤ levelWide)
    (h : x ∈ chamber X c) (k : y ∈ chamber X c) :
    len (x-y) ≤ 1/2000 ∧ len (safePoint-arc x y) ≤ 1/4000 := by
  have a := near_center hx hc h
  have b := near_center hx hc k
  refine ⟨?_,blend_small portion_ok.1.le portion_ok.2 a b⟩
  rw [len_flip] at a
  linarith only [len_chain x safePoint y,a,b]

theorem blend_rate_range (h : len (x-y) ≤ 1/2000) :
    0 ≤ blendRate x y ∧ blendRate x y ≤ 1 := by
  rw [len_bound (by norm_num : (0:ℝ) ≤ 1/2000),sq3_diff] at h
  unfold blendRate portion
  constructor <;> linarith only [h,chord_nonneg x y]

theorem moved_norm (h : sq3 x=1) (k : sq3 y=1) (near : len (x-y) ≤ 1/2000)
    (small : len (safePoint-arc x y) ≤ 1/4000) :
    0 < len (movedPoint x y) ∧ len (movedPoint x y) ≤ 1 ∧
    1-len (movedPoint x y) ≤ (191/10^7)*blendRate x y := by
  let u := blendRate x y
  have hn : chord (arc x y) safePoint ≤ (1/4000)^2 := by
    rw [len_flip,len_bound (by norm_num : (0:ℝ) ≤ 1/4000),sq3_diff] at small
    exact small
  have h0 : 0 ≤ u := (blend_rate_range near).1
  have h1 : u ≤ 1 := (blend_rate_range near).2
  have ea : 1-sq3 (arc x y) = (1-portion)*(19/10^6)*u := by
    rw [arc,← len_sq,blend_norm h k]
    unfold u blendRate
    ring
  have eq := blend_general (x:=arc x y) safe_unit u
  rw [ea] at eq
  have hp := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hc := chord_nonneg (arc x y) safePoint
  have low : 0 ≤ 1-sq3 (movedPoint x y) := by
    rw [movedPoint,eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr portion_ok.2) (by norm_num)) h0)) (mul_nonneg hp hc)
  have high : 1-sq3 (movedPoint x y) ≤ (191/10^7)*u := by
    have f : u*(1-u)*chord (arc x y) safePoint ≤ u*(1/4000)^2 :=
      (mul_le_mul_of_nonneg_left hn hp).trans (mul_le_mul_of_nonneg_right
        (by nlinarith only [sq_nonneg u]) (sq_nonneg _))
    change 1-sq3 (blend u (arc x y) safePoint) ≤ _
    rw [eq]
    unfold portion
    linarith only [f,h0,sq_nonneg u]
  have l := len_nonneg (movedPoint x y)
  have e := len_sq (movedPoint x y)
  have b : len (movedPoint x y) ≤ 1 := (len_bound zero_le_one).mpr (by linarith only [low])
  exact ⟨by nlinarith only [e,l,high,h1],b,by
    change 1-len (movedPoint x y) ≤ (191/10^7)*u
    linarith only [mul_nonneg l (sub_nonneg.mpr b),e,high]⟩

theorem moved_feasible (hx : Located X) (hc : Sat threshold c)
    (hc0 : 0≤c) (hc1 : c ≤ 1) (hu : c≤levelWide) (h : x ∈ chamber X c)
    (k : y ∈ chamber X c) : unitize (movedPoint x y) ∈ chamber X c := by
  obtain ⟨near,small⟩ := chamber_tiny hx hu h k
  obtain ⟨pos,_,bound⟩ := moved_norm h.1 k.1 near small
  obtain ⟨h0,h1⟩ := blend_rate_range near
  refine ⟨unitized pos,?_⟩
  intro i
  have hmid : inner3 (X i) (arc x y) ≤ c := by
    rw [arc,blend_eval]
    linarith only [mul_le_mul_of_nonneg_left (h.2 i) (sub_nonneg.mpr portion_ok.2),
      mul_le_mul_of_nonneg_left (k.2 i) portion_ok.1.le]
  have hupp : inner3 (X i) (movedPoint x y) ≤ c-198/10^7*blendRate x y := by
    rw [movedPoint,blend_eval]
    linarith only [mul_le_mul_of_nonneg_left hmid (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left (safe_slack hx hc i) h0]
  have id : inner3 (X i) (unitize (movedPoint x y)) =
      inner3 (X i) (movedPoint x y)/len (movedPoint x y) := by
    simp only [unitize,inner3];ring
  rw [id,div_le_iff₀ pos]
  linarith only [hupp,mul_le_mul_of_nonneg_left bound hc0,mul_le_mul_of_nonneg_right hc1 h0,h0]

theorem moved_error (h : sq3 x=1) (k : sq3 y=1) (near : len (x-y) ≤ 1/2000)
    (small : len (safePoint-arc x y) ≤ 1/4000) :
    len (unitize (movedPoint x y)-arc x y) ≤ 15*portion*chord x y := by
  obtain ⟨pos,hi,loss⟩ := moved_norm h k near small
  have h0 := (blend_rate_range near).1
  apply (len_chain _ (movedPoint x y) _).trans
  rw [norm_change pos hi]
  have e : movedPoint x y-arc x y = blendRate x y • (safePoint-arc x y) := by
    rw [movedPoint,blend_vec,add_sub_cancel_left]
  rw [e,len_scale h0]
  have h' := mul_le_mul_of_nonneg_left small h0
  unfold blendRate portion at loss h' ⊢
  linarith only [loss,h',chord_nonneg x y]

end Tammes23.Chamber
