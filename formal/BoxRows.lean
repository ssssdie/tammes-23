import Unary

/-! # Integer affine rows, including collapsed rectangles

Each site's two unit parameters serve all rows at once. The slope
heuristic and conventions for rounding slopes are immaterial: the
four or sixteen corner inequalities certify the proposed intercept.
-/

noncomputable section
namespace Tammes23.Tree
open Grid Finset
open Example (Free Planar)
set_option maxHeartbeats 2200000

def cube (x : P) := InBox (0,0) (1,1) x
def chart (C : Cell) := phys (pt C.lo) (pt C.hi)
def rect (C : Cell) (b : Corner) : Pt :=
  (if b.1 then C.hi.1 else C.lo.1, if b.2 then C.hi.2 else C.lo.2)
def sky (a : Pt) (b : Corner) : ℤ := (if b.1 then a.1 else 0) + (if b.2 then a.2 else 0)

theorem param {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ a+(b-a)*t=x := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have hs := sub_pos.mpr h
  refine ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) hs.le,
    (div_le_one hs).mpr (by linarith),?_⟩
  rw [mul_div_cancel₀ _ hs.ne'];ring

theorem box_param {C : Cell} {x : P} (ok : Valid C) (h : Holds C x) :
    ∃ z, cube z ∧ chart C z=x := by
  obtain ⟨a,b,c,d⟩ := inside_box ok h
  obtain ⟨v,hv,hv',he⟩ := param a b
  obtain ⟨w,hw,hw',hf⟩ := param c d
  exact ⟨(v,w),⟨hv,hv',hw,hw'⟩,Prod.ext he hf⟩

theorem rect_chart (C : Cell) (b : Corner) : pt (rect C b) = chart C (corner b) := by
  obtain ⟨i,j⟩ := b
  cases i <;> cases j <;> simp [chart,pt,liftPt,phys,corner,rect]

theorem sky_real (a : Pt) (b : Corner) : (sky a b:ℝ) = form (Mesh.raw a) (corner b) := by
  obtain ⟨i,j⟩ := b
  cases i <;> cases j <;> simp [form,Mesh.raw,sky,corner]

def OneRow (C : Cell) (w : Wall) (a : Pt) (b : ℤ) : Prop :=
  ∀ v, sky a v - test w (rect C v) / 4096 ≤ b

def TwoRow (C D : Cell) (a d : Pt) (b : ℤ) : Prop :=
  ∀ v u, sky a v + sky d u - integerPair false D (rect C v) (rect D u) / 4096 ≤ b

theorem one_row_valid {C : Cell} {z : P} (hz : cube z)
    {w : Wall} (feas : value w (chart C z) ≤ 0)
    {a : Pt} {b : ℤ} (hr : OneRow C w a b) :
    form (Mesh.raw a) z ≤ (b:ℝ) := by
  let F (v : Corner) := ((test w (rect C v) / 4096 : ℤ):ℝ)
  apply unary_row (F:=F) hz
  · intro i
    rw [← sky_real]
    unfold F
    exact_mod_cast hr i
  have hb (i : Corner) : 4096*F i ≤ value w (chart C (corner i)) := by
    rw [← rect_chart,value_at]
    exact row_shift le_rfl
  have h := corner_mean hz (pt C.lo) (pt C.hi)
  have hh := avg_le h.pos hb
  have pull (x y : ℝ) : x*(4096*y) = 4096*(x*y) := by ring
  simp only [pull,← mul_sum,value,level,mul_add,sum_add_distrib,avg_const h.total,chart,
    avg_form h] at hh
  unfold value level chart at feas
  linarith only [hh,feas]

theorem two_row_valid {C D : Cell} {z y : P} (hz : cube z) (hy : cube y)
    (inside : Holds D (chart D y)) (ok : Valid D)
    (dom : Mesh.Domain (chart D y))
    (sep : score ((1-Mesh.cPlus)/2) (chart C z) (chart D y) ≤ 0)
    {a d : Pt} {b : ℤ} (hr : TwoRow C D a d b) :
    form (Mesh.raw a) z + form (Mesh.raw d) y ≤ (b:ℝ) := by
  let F (v u : Corner) := ((integerPair false D (rect C v) (rect D u) / 4096 : ℤ):ℝ)
  obtain ⟨hl,hu,hl',hu'⟩ := inside_box ok inside
  apply separated_implies_row (F:=F) (scale:=4096/scale) hz hy (hl.trans hu) (hl'.trans hu')
    Mesh.threshold_lt Mesh.k_lo dom.1 ((chart_separation _ _).mpr sep)
    (div_pos (by norm_num) scale_pos)
  · intro v u
    have hh := row_shift (corrected_round false D (rect C v) (rect D u))
    rw [rect_chart,rect_chart] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ scale_pos,mul_comm _ scale]
    exact hh
  · intro v u
    rw [← sky_real,← sky_real]
    unfold F
    exact_mod_cast hr v u

end Tammes23.Tree
