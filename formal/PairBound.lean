import Retain

/-! # Two-sided integer scores at an arbitrary intermediate polygon

Subtracting the positive curvature times squared distance from the
box centre makes the score concave on the opposite polygon. This is
the boundary correction expressed without a choice of convex weights.
-/

noncomputable section
namespace Tammes23.Tree
open Grid
set_option maxHeartbeats 2200000

def kGrid : ℝ := (Mesh.K:ℝ)/Mesh.S
def scale : ℝ := (Mesh.M:ℝ)^2
def center (C : Cell) : P :=
  (((pt C.lo).1+(pt C.hi).1)/2,((pt C.lo).2+(pt C.hi).2)/2)
def bend (a : P) := max 0 (kGrid*ell a-1)
def adjusted (a r x : P) := score kGrid a x - bend a*dsq x r

theorem scale_pos : 0 < scale := pow_pos Mesh.mr_pos _
theorem adjusted_concave (a r : P) : ConcaveScore (adjusted a r) := by
  intro p q t h0 h1
  have h : 0 ≤ 1-kGrid*ell a+bend a := by unfold bend;linarith [le_max_right 0 (kGrid*ell a-1)]
  have pos := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (mul_nonneg h (sqdist_nonneg p q))
  have id : adjusted a r (along p q t) - interp t (adjusted a r p) (adjusted a r q) =
      t*(1-t)*((1-kGrid*ell a+bend a)*dsq p q) := by
    simp only [adjusted,score,ell,dsq,rad,along,interp];ring
  exact sub_nonneg.mp (id ▸ pos)

theorem cap_adjustment (a r x : P) : adjusted a r x ≤ score kGrid a x :=
  sub_le_self _ (mul_nonneg (le_max_left _ _) (sqdist_nonneg _ _))

theorem corrected_vertex {C : Cell} (ok : Valid C) {v : Pt} (hv : Vertex C v) (a : P) :
    score kGrid a (pt v)-correction kGrid a (dsq (pt C.hi) (pt C.lo)) ≤
      adjusted a (center C) (pt v) := by
  obtain ⟨xl,xh,yl,yh⟩ := Mesh.in_box (ok.bounds _ hv)
  have h : dsq (pt v) (center C) ≤ dsq (pt C.hi) (pt C.lo)/4 := by
    unfold pt center dsq
    linarith only [box_radius xl xh,box_radius yl yh]
  unfold adjusted correction bend
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (le_max_left _ _)) _

/-- In the reverse orientation the correction changes but the product
    can still be rounded from the first polygon in the original order. -/
def integerPair (rev : Bool) (C : Cell) (v w : Pt) :=
  (if rev then pair Mesh.K Mesh.S Mesh.M w v else pair Mesh.K Mesh.S Mesh.M v w) -
    penalty Mesh.K Mesh.S Mesh.M v C.hi C.lo

theorem corrected_round (rev : Bool) (C : Cell) (v w : Pt) :
    (integerPair rev C v w:ℝ) ≤ scale * (score kGrid (pt v) (pt w) -
      correction kGrid (pt v) (dsq (pt C.hi) (pt C.lo))) := by
  cases rev
  · exact Grid.forward Mesh.s_pos Mesh.m_pos v w C.hi C.lo
  · exact Grid.reverse Mesh.s_pos Mesh.m_pos w v C.hi C.lo

theorem point_lower {C : Cell} (ok : Valid C) {y : P} (inside : Holds C y)
    {b : ℤ} {rev : Bool} {v : Pt} (h : Each C (fun w => b ≤ integerPair rev C v w)) :
    (b:ℝ) ≤ scale * score kGrid (pt v) y := by
  obtain ⟨w,hw,hmin⟩ := vertex_has_small ok inside (adjusted_concave (pt v) (center C))
  have hh : (b:ℝ) ≤ (integerPair rev C v w:ℝ) := by exact_mod_cast h.on hw
  refine hh.trans ((corrected_round rev C v w).trans ?_)
  exact mul_le_mul_of_nonneg_left
    ((corrected_vertex ok hw _).trans (hmin.trans (cap_adjustment _ _ _))) scale_pos.le

def PairTest (C D : Cell) (rev : Bool) (s : Sheet) :=
  Each C fun v => Each D fun w => entry s v ≤ integerPair rev D v w

theorem pair_estimate {C D : Cell} {rev : Bool} {s : Sheet} {x y : P}
    (ok : Valid D) (inside : Holds D y) (hd : Mesh.Domain y)
    (hp : score ((1-Mesh.cPlus)/2) x y ≤ 0) (pass : PairTest C D rev s) :
    ∃ g, ConcaveScore g ∧ LowerAt C s g ∧ g x ≤ 0 := by
  refine ⟨fun z => scale*score kGrid z y,
    concave_scale scale_pos.le (pair_concave (disk_curvature Mesh.threshold_lt Mesh.k_lo hd.1)),
    fun v hv => point_lower ok inside (Each.on pass hv),?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos scale_pos.le ((score_monotone Mesh.k_lo x y).trans hp)

end Tammes23.Tree
