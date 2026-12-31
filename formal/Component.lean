import Alignment

/-! # From one nearby orbit to a whole connected component

The constructive part ends with a concrete packing and a theorem for its
component. For the global conclusion the remaining input is a statement
about one member per component, with no alignment or quantitative
rigidity assumption. This is the geometric interface to the separate
coverage argument, not a formal verification of the subdivision.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxHeartbeats 1800000

abbrev Packing := Label → V
abbrev Order23 := Equiv.Perm Label
def cap : ℝ := 7228469849/10^10
def configs (m : ℝ) : Set Packing := {y | (∀ i, sq3 (y i) = 1) ∧
    ∀ i j, i ≠ j → inner3 (y i) (y j) ≤ m}

def chosen (π : Order23) (y : Packing) : Site → V := first22 (y ∘ π)
def error (x : Site → V) (π : Order23) (y : Packing) := orbitDist x (chosen π y)
def Seeded (x : Site → V) (π : Order23) (S : Set Packing) :=
  ∃ y ∈ S, ∃ R ∈ frames, cost x (chosen π y) R ≤ 123/10^6

def Covered (x : Site → V) := ∀ y ∈ configs cap,
  ∃ π, Seeded x π (connectedComponentIn (configs cap) y)

def GrowthFor (x : Site → V) (c : ℝ) :=
  ∀ (y : Site → V) (m : ℝ), UnitTuple y → Aligned x y → Below y m →
    growth (1/9007) c (Radius x y) ≤ m-c

def Conclusion (x : Site → V) (c : ℝ) (π : Order23) (y : Packing) (m : ℝ) :=
  c ≤ m ∧ error x π y < 3/10^7 ∧ error x π y ≤ 9050*(m-c) ∧
    (m ≤ c → ∃ R ∈ frames, x = orient R (chosen π y))

theorem error_cont (x : Site → V) (π : Order23) : Continuous (error x π) :=
  (dist_cont x).comp (continuous_pi (fun i => continuous_apply (π ⟨i.val,by omega⟩)))

theorem realized_feasible {c : ℝ} {z : Packing} (hz : Realization c z) : z ∈ configs c := by
  have le (i j : Label) (h : i < j) : inner3 (z i) (z j) ≤ c := by
    have hh := hz.2.2.2 i j h
    split at hh <;> linarith
  refine ⟨hz.2.2.1,?_⟩
  intro i j ij
  rcases lt_or_gt_of_ne ij with h|h
  · exact le i j h
  · rw [swap_pair]; exact le j i h

theorem configs_mono {a b : ℝ} (h : a ≤ b) : configs a ⊆ configs b := by
  intro y hy
  exact ⟨hy.1,fun i j ij => (hy.2 i j ij).trans h⟩

theorem chosen_unit {y : Packing} {m : ℝ} (hy : y ∈ configs m) (π : Order23) :
    UnitTuple (chosen π y) := fun i => hy.1 (π ⟨i.val,by omega⟩)

theorem chosen_below {y : Packing} {m : ℝ} (hy : y ∈ configs m) (π : Order23) :
    Below (chosen π y) m := by
  intro i j hij
  exact hy.2 (π ⟨i.val,by omega⟩) (π ⟨j.val,by omega⟩)
    (π.injective.ne (fun h => hij (Fin.ext (congrArg (fun j : Label => j.val) h))))

theorem orbit_growth {x : Site → V} {c m : ℝ} (g : GrowthFor x c)
    {y : Packing} (hy : y ∈ configs m) (π : Order23) :
    growth (1/9007) c (error x π y) ≤ m-c := by
  obtain ⟨R,hR,eq,least⟩ := attained x (chosen π y)
  unfold error
  rw [eq]
  exact g _ m (action_unit hR (chosen_unit hy π)) (aligned_at_min x _ hR least)
    (action_below hR (chosen_below hy π))

theorem seed_error {x : Site → V} {π : Order23} {S : Set Packing} (rep : Seeded x π S) :
    ∃ y ∈ S, error x π y ≤ reach := by
  obtain ⟨y,hy,Q,hQ,h⟩ := rep
  obtain ⟨R,_,eq,least⟩ := attained x (chosen π y)
  exact ⟨y,hy,eq.trans_le ((least Q hQ).trans h)⟩

theorem component_tube {c : ℝ} {z : Packing} (hz : Realization c z)
    (g : GrowthFor (first22 z) c) {S : Set Packing} (hs : IsPreconnected S)
    (sub : S ⊆ configs cap) {π : Order23} (rep : Seeded (first22 z) π S) :
    ∀ y ∈ S, ∀ m : ℝ, y ∈ configs m → Conclusion (first22 z) c π y m := by
  have hc : c ≤ 723/1000 := by linarith only [hz.2.1]
  have gap : cap-c ≤ budget := by unfold cap budget; linarith only [hz.1]
  have tube := component_bound (γ:=1/9007) (c:=c) (D:=error (first22 z) π)
    (ε:=fun _ => cap-c) le_rfl hc hs (error_cont _ _).continuousOn
    (fun _ _ => dist_nonneg _ _) (fun _ _ => gap)
    (fun y hy _ => orbit_growth g (sub hy) π) (seed_error rep)
  intro y hy m hm
  have tiny := (tube y hy).1
  have ar := orbit_growth g hm π
  have h0 : 0 ≤ error (first22 z) π y := dist_nonneg _ _
  have bound := (small_linear h0 tiny.le).trans
    ((growth_lower h0 (tiny.le.trans (by norm_num [small,reach] : small ≤ reach))
      le_rfl hc).trans ar)
  refine ⟨by linarith,tiny,by linarith,?_⟩
  intro he
  have hzero : error (first22 z) π y = 0 := by linarith
  exact dist_zero hzero

theorem itself_seeds {c : ℝ} {z : Packing} (hz : Realization c z) :
    Seeded (first22 z) (Equiv.refl _) (connectedComponentIn (configs cap) z) := by
  have he : z ∈ configs cap := configs_mono (by unfold cap; linarith only [hz.2.1])
    (realized_feasible hz)
  refine ⟨z,mem_connectedComponentIn he,standard,standard_mem,?_⟩
  have hh : orient standard (chosen (Equiv.refl _) z) = first22 z :=
    funext fun i => act_standard _
  unfold cost
  rw [hh]
  norm_num [Radius,chord]

/-- Unconditional: there is such a real code; the displayed lower bound,
    error estimate and equality description hold on its entire component. -/
theorem component_optimum :
    ∃ (c : ℝ) (z : Packing), Realization c z ∧ z ∈ configs c ∧
    ∀ y ∈ connectedComponentIn (configs cap) z, ∀ m : ℝ, y ∈ configs m →
      Conclusion (first22 z) c (Equiv.refl _) y m := by
  obtain ⟨c,z,hz,g⟩ := growth_example
  exact ⟨c,z,hz,realized_feasible hz,component_tube hz g
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (itself_seeds hz)⟩

def OptimalCore (c : ℝ) (z : Packing) :=
  (∀ y ∈ configs cap, ∃ π, ∀ w ∈ connectedComponentIn (configs cap) y,
    ∀ m : ℝ, w ∈ configs m → Conclusion (first22 z) c π w m) ∧
  (∀ (m : ℝ) (y : Packing), y ∈ configs m → c ≤ m) ∧
  (∀ y ∈ configs c, ∃ π, ∃ R ∈ frames, first22 z = orient R (chosen π y))

/-- Conditional on the external coverage interface. A single assignment
    works on every member of each component at the relaxed threshold. -/
theorem global_of_coverage {c : ℝ} {z : Packing} (hz : Realization c z)
    (g : GrowthFor (first22 z) c) (cover : Covered (first22 z)) :
    OptimalCore c z := by
  have hc : c ≤ cap := by unfold cap; linarith only [hz.2.1]
  have main (y : Packing) (hy : y ∈ configs cap) :
      ∃ π, ∀ w ∈ connectedComponentIn (configs cap) y,
        ∀ m : ℝ, w ∈ configs m → Conclusion (first22 z) c π w m := by
    obtain ⟨π,rep⟩ := cover y hy
    exact ⟨π,component_tube hz g isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) rep⟩
  refine ⟨main,?_,?_⟩
  · intro m y hy
    rcases le_total cap m with h|h
    · exact hc.trans h
    have hy' := configs_mono h hy
    obtain ⟨π,hπ⟩ := main y hy'
    exact (hπ y (mem_connectedComponentIn hy') m hy).1
  · intro y hy
    have hy' := configs_mono hc hy
    obtain ⟨π,hπ⟩ := main y hy'
    exact ⟨π,(hπ y (mem_connectedComponentIn hy') c hy).2.2.2 le_rfl⟩

end Tammes23.Example
