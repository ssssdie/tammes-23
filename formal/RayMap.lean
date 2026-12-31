import CapCut

/-! # A unique spherical crossing on every ray from the tip

The parameter is the total slack divided by 1/4000, not an angular
coordinate. The barycentric coordinates on the base of the pyramid
are exactly the three normalized slacks, including on edges.
-/

noncomputable section
namespace Tammes23.Chamber
open Finset
open Example (Axis Site dot_addR dot_mulR nz_length dot_subL dot_subR swap_pair)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def simplex : Set (Axis → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i=1}
abbrev Bary := ↥simplex
def point (X : Site → V) (c : ℝ) (u : Bary) : V :=
  ∑ i, u.val i • tip X c (some i)
def line (a b : V) (t : ℝ) := (1-t) • a + t • b
def cutLine (X : Site → V) (c : ℝ) (u : Bary) := line (tip X c none) (point X c u)

theorem avg_strict (u : Bary) {f : Axis → ℝ} {r : ℝ} (h : ∀ i, f i < r) :
    ∑ i, u.val i * f i < r := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  have he := avg_le u.property.1 (fun j => hi j (mem_univ j))
  rw [avg_const u.property.2] at he
  exact he.trans_lt (h i)

theorem point_dot (X : Site → V) (c : ℝ) (u : Bary) (a : V) :
    inner3 a (point X c u) = ∑ i, u.val i * inner3 a (tip X c (some i)) := by
  simp only [point,Fin.sum_univ_three,dot_addR,dot_mulR]

theorem midpoint (v w : V) : 2*inner3 v w ≤ sq3 v + sq3 w := by
  have h := nz_length (v-w)
  simp only [sq3,dot_subL,dot_subR,swap_pair w v] at h ⊢
  linarith only [h]

theorem line_dot (a b v : V) (t : ℝ) :
    inner3 v (line a b t) = (1-t)*inner3 v a + t*inner3 v b := by
  rw [line,dot_addR,dot_mulR,dot_mulR]

theorem sphere_cut (a b : V) (ha : 1 < sq3 a) (hb : sq3 b < 1) :
    ∃ t, 0<t ∧ t<1 ∧ sq3 (line a b t)=1 := by
  have cont : Continuous (line a b) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have f : Continuous (fun t => sq3 (line a b t)) := Example.dot_cont cont cont
  have h0 : 1 < sq3 (line a b 0) := by simpa [line] using ha
  have h1 : sq3 (line a b 1) < 1 := by simpa [line] using hb
  obtain ⟨t,⟨l,r⟩,he⟩ := intermediate_value_Icc' (le_of_lt zero_lt_one) f.continuousOn
    (show (1:ℝ) ∈ Set.Icc (sq3 (line a b 1)) (sq3 (line a b 0)) from ⟨h1.le,h0.le⟩)
  refine ⟨t,l.lt_of_ne ?_,r.lt_of_ne ?_,he⟩
  · rintro rfl; exact h0.ne' he
  · rintro rfl; exact h1.ne he

theorem no_later {a b : V} (hb : sq3 b < 1) {t s : ℝ} (hs : s ≤ 1)
    (ht : sq3 (line a b t)=1) (hu : sq3 (line a b s)=1) : ¬ t<s := by
  intro lt
  let v := line a b s
  have h1 : inner3 v (line a b t) ≤ 1 := by linarith only [midpoint v (line a b t),hu,ht]
  have h2 : inner3 v b < 1 := by linarith only [midpoint v b,hu,hb]
  have id : (1-t)*inner3 v (line a b s) =
      (1-s)*inner3 v (line a b t) + (s-t)*inner3 v b := by
    rw [line_dot,line_dot];ring
  have h3 : inner3 v (line a b s) = 1 := hu
  rw [h3] at id
  linarith only [id,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs),
    mul_lt_mul_of_pos_left h2 (sub_pos.mpr lt)]

variable {X : Site → V} {c : ℝ}

theorem Pyramid.inside (p : Pyramid X c) (u : Bary) : sq3 (point X c u)<1 := by
  let v := point X c u
  have h (i : Axis) : inner3 v (tip X c (some i)) < (sq3 v + 1)/2 := by
    linarith only [midpoint v (tip X c (some i)),p.inner i]
  have he := avg_strict u h
  rw [← point_dot] at he
  change sq3 v < (sq3 v + 1)/2 at he
  exact (by linarith : sq3 v < 1)

theorem Pyramid.slack_line (p : Pyramid X c) (u : Bary) (t : ℝ) (i : Axis) :
    slack X c (cutLine X c u t) i = t/4000*u.val i := by
  have hb : inner3 (X (support i)) (point X c u) = c-u.val i/4000 := by
    rw [point_dot]
    have val (j : Axis) : inner3 (X (support i)) (tip X c (some j)) =
        c - if j=i then 1/4000 else 0 := by
      rw [p.levels_ok]
      simp only [levels,Option.some.injEq]
      split_ifs <;> simp
    simp only [val,mul_sub,sum_sub_distrib,avg_const u.property.2,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,if_true]
    ring
  rw [slack,cutLine,line_dot,p.levels_ok,hb]
  simp only [levels,reduceCtorEq,if_false]
  ring

theorem Pyramid.other_line (p : Pyramid X c) (u : Bary) {t : ℝ} (ht : 0 ≤ t) (hu : t<1)
    (i : Site) (hi : ∀ j, i ≠ support j) : inner3 (X i) (cutLine X c u t) < c := by
  have hv : inner3 (X i) (point X c u) < c := by
    rw [point_dot]
    exact avg_strict _ (fun j => p.strict (some j) i hi)
  rw [cutLine,line_dot]
  linarith only [mul_lt_mul_of_pos_left (p.strict none i hi) (sub_pos.mpr hu),
    mul_le_mul_of_nonneg_left hv.le ht]

theorem Pyramid.crossing (p : Pyramid X c) (u : Bary) :
    ∃ t, 0<t ∧ t<1 ∧ cutLine X c u t ∈ chamber X c := by
  obtain ⟨t,h0,h1,unit⟩ := sphere_cut _ _ p.outer (p.inside u)
  refine ⟨t,h0,h1,unit,?_⟩
  intro i
  by_cases h : ∀ j, i ≠ support j
  · exact (p.other_line u h0.le h1 i h).le
  push_neg at h
  obtain ⟨j,rfl⟩ := h
  apply sub_nonneg.mp
  change 0 ≤ slack X c (cutLine X c u t) j
  rw [p.slack_line]
  exact mul_nonneg (by positivity) (u.property.1 j)

end Tammes23.Chamber
