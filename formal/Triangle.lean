import RayMap
import Mathlib.Topology.Homeomorph.Lemmas

/-! # A face-preserving homeomorphism for the exact free point

The ratio map is continuous, bijective and defined entirely by the
three incident cosines. All other inequalities are strict on its domain.
-/

noncomputable section
namespace Tammes23.Chamber
open Finset
open Example (Axis Site)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

variable {X : Site → V} {c : ℝ}

theorem Pyramid.mass (p : Pyramid X c) {y : V} (h : y ∈ chamber X c) :
    0 < total X c y := by
  have hn (i : Axis) : 0 ≤ slack X c y i := sub_nonneg.mpr (h.2 _)
  by_contra! bad
  have he (i : Axis) : slack X c y i=0 :=
    le_antisymm ((single_le_sum (f:=slack X c y) (fun j _ => hn j) (mem_univ i)).trans bad) (hn i)
  have eq : y=tip X c none := by
    apply p.unique
    intro i
    rw [p.levels_ok]
    exact (sub_eq_zero.mp (he i)).symm
  exact p.outer.ne' (eq ▸ h.1)

def coords (p : Pyramid X c) (y : chamber X c) : Bary :=
  ⟨fun i => slack X c y.val i / total X c y.val, by
    have hp := p.mass y.property
    refine ⟨fun i => div_nonneg (sub_nonneg.mpr (y.property.2 _)) hp.le,?_⟩
    rw [← Example.divide_sum]
    exact div_self hp.ne'⟩

theorem coords_zero (p : Pyramid X c) (y : chamber X c) (i : Axis) :
    (coords p y).val i = 0 ↔ inner3 (X (support i)) y.val = c := by
  change slack X c y.val i / total X c y.val = 0 ↔ _
  rw [div_eq_zero_iff,or_iff_left (p.mass y.property).ne',slack,sub_eq_zero,eq_comm]

theorem point_on_line (p : Pyramid X c) (y : chamber X c) :
    y.val = cutLine X c (coords p y) (4000*total X c y.val) := by
  apply p.unique
  intro i
  have e : slack X c y.val i = slack X c (cutLine X c (coords p y) (4000*total X c y.val)) i := by
    rw [p.slack_line]
    have ht := (p.mass y.property).ne'
    simp only [coords]
    field_simp
  unfold slack at e
  linarith only [e]

theorem all_quiet (p : Pyramid X c) (y : chamber X c)
    (i : Site) (hi : ∀ j, i ≠ support j) : inner3 (X i) y.val < c := by
  have lt := p.short _ y.property
  have pos := p.mass y.property
  rw [point_on_line p y]
  exact p.other_line _ (by positivity) (by linarith only [lt]) _ hi

theorem coords_injective (p : Pyramid X c) : Function.Injective (coords p) := by
  intro y z he
  have a := point_on_line p y
  have b := point_on_line p z
  rw [he] at a
  have hy := y.property.1
  have hz := z.property.1
  rw [a] at hy
  rw [b] at hz
  have eq : 4000*total X c y.val = 4000*total X c z.val := by
    have h := p.inside (coords p z)
    have sy : 4000*total X c y.val ≤ 1 := by linarith only [p.short _ y.property]
    have sz : 4000*total X c z.val ≤ 1 := by linarith only [p.short _ z.property]
    exact le_antisymm (not_lt.mp (no_later h sy hz hy)) (not_lt.mp (no_later h sz hy hz))
  exact Subtype.ext (a.trans ((congrArg (cutLine X c (coords p z)) eq).trans b.symm))

theorem coords_surjective (p : Pyramid X c) : Function.Surjective (coords p) := by
  intro u
  obtain ⟨t,ht,_,h⟩ := p.crossing u
  refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
  have mass : total X c (cutLine X c u t) = t/4000 := by
    simp only [total,p.slack_line,← mul_sum,u.property.2,mul_one]
  funext i
  simp only [coords,p.slack_line,mass]
  field_simp

theorem chamber_compact (X : Site → V) (c : ℝ) : IsCompact (chamber X c) := by
  have sphere : IsClosed {y : V | sq3 y=1} :=
    isClosed_eq (Example.dot_cont continuous_id continuous_id) continuous_const
  have walls : IsClosed {y : V | ∀ i, inner3 (X i) y ≤ c} :=
    Example.closed_all fun _ => isClosed_le (Example.dot_cont continuous_const continuous_id)
      continuous_const
  exact IsCompact.of_isClosed_subset (isCompact_Icc (a:=((-1,-1,-1):V)) (b:=((1,1,1):V)))
    (sphere.inter walls) (fun _ h => Example.unit_box h.1)

theorem coords_continuous (p : Pyramid X c) : Continuous (coords p) := by
  have scalar (i : Axis) : Continuous (fun y : chamber X c => slack X c y.val i) :=
    continuous_const.sub (Example.dot_cont continuous_const continuous_subtype_val)
  have sum : Continuous (fun y : chamber X c => total X c y.val) :=
    continuous_finset_sum _ (fun i _ => scalar i)
  exact (continuous_pi (fun i => (scalar i).div sum
    (fun y => (p.mass y.property).ne'))).subtype_mk _

def homeo (p : Pyramid X c) : (chamber X c) ≃ₜ Bary :=
  letI : CompactSpace (chamber X c) := isCompact_iff_compactSpace.mp (chamber_compact X c)
  Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective _ ⟨coords_injective p,coords_surjective p⟩) (coords_continuous p)

def Triangle (X : Site → V) (c : ℝ) : Prop :=
  ∃ f : (chamber X c) ≃ₜ Bary, ∀ y : chamber X c, ∀ i : Site,
    inner3 (X i) y.val = c ↔ ∃ j, i=support j ∧ (f y).val j=0

theorem triangle_of_pyramid (p : Pyramid X c) : Triangle X c := by
  refine ⟨homeo p,?_⟩
  intro y i
  constructor
  · intro he
    by_contra! bad
    have hn (j : Axis) : i ≠ support j := by
      intro hij
      subst i
      exact bad _ rfl ((coords_zero p y j).mpr he)
    exact (all_quiet p y i hn).ne he
  · rintro ⟨j,rfl,h⟩
    exact (coords_zero p y j).mp h

theorem core_and_chamber (trees : Tree.Forest) :
    ∃ (c : ℝ) (z : Example.Packing), Example.Realization c z ∧ z ∈ Example.configs c ∧
      Example.OptimalCore c z ∧ Triangle (Example.first22 z) c := by
  obtain ⟨c,z,real,box,growth⟩ := Example.located_example
  have cover := Example.coverage_of_subdivision Example.representatives_exist
    (Tree.forest_valid trees) box
  exact ⟨c,z,real,Example.realized_feasible real,Example.global_of_coverage real growth cover,
    triangle_of_pyramid (pyramid box (located_cosine real))⟩

end Tammes23.Chamber
