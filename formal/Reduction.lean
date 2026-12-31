import TemplateHit
import Roots

/-! # The interface between the geometric proof and the computation

The first reduction asks for two anchors and three marks in each
component; Representative.lean proves that assertion. The second
asks about occupied roots and matches at the rational threshold.
The integer derivation rules below the Tree namespace discharge
this second assertion subject to a discrete certificate.
-/

noncomputable section
namespace Tammes23.Example
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

abbrev Free := Fin 21
def freeIndex (i : Free) : Label := ⟨i.val+2,by omega⟩
def present (R : Frame) (ρ : Order23) (w : Packing) : Packing := fun i => act R (w (ρ i))
def projected (y : Packing) (i : Free) := project (y (freeIndex i))
def Marked (p : Free → P) :=
  (∃ i, Mesh.ArcMark (p i) (1/2) ∧ 0 ≤ (p i).2) ∧
  (∃ j, Mesh.ArcMark (p j) (17/20) ∧ (p j).2 ≤ 0) ∧
  (∃ k, (p k).1 = Mesh.cPlus/Mesh.sigma)
def Anchors (y : Packing) := y 0 = (0,0,1) ∧ y 1 = east

/-- Representative selection and normalization, proved in Representative.lean. -/
def Representatives := ∀ y ∈ configs cap,
  ∃ w ∈ connectedComponentIn (configs cap) y,
    ∃ R ∈ frames, ∃ ρ, Anchors (present R ρ w) ∧ Marked (projected (present R ρ w))

def Occupies (p : Free → P) (rank : ℕ) (f : Free → Fin 28) :=
  Function.Injective f ∧ Mesh.unpack 0 28 21 rank = Mesh.occupied f ∧
  ∀ i, Mesh.Contains Mesh.point (Mesh.polygons.get (f i)) (p i)

def Planar (p : Free → P) :=
  (∀ i, Mesh.Domain (p i)) ∧
  (∀ i j, i ≠ j → score ((1-Mesh.cPlus)/2) (p i) (p j) ≤ 0) ∧ Marked p

/-- The geometric conclusion needed from the forest.
    Ranks and the assignment to original cells are explicitly quantified. -/
def Subdivision := ∀ rank < 1184040, ∀ (p : Free → P) (f : Free → Fin 28),
  Occupies p rank f → Planar p → ∀ y : Packing, Anchors y →
    (∀ i, y (freeIndex i) = stereo (p i)) → ∃ π, Matched y π

theorem present_feasible {R : Frame} (hr : R ∈ frames) (ρ : Order23)
    {w : Packing} (hw : w ∈ configs cap) : present R ρ w ∈ configs cap := by
  constructor
  · intro i
    unfold sq3 present
    rw [isometry hr]
    exact hw.1 _
  · intro i j hij
    unfold present
    rw [isometry hr]
    exact hw.2 _ _ (ρ.injective.ne hij)

theorem to_roots {y : Packing} (hy : y ∈ configs cap)
    (a : Anchors y) (h : Marked (projected y)) :
    Planar (projected y) ∧ (∀ i, y (freeIndex i) = stereo (projected y i)) ∧
    ∃ r < 1184040, ∃ f, Occupies (projected y) r f := by
  let t (i : Free) := y (freeIndex i)
  have hc : Mesh.cPlus = cap := by norm_num [cap,Mesh.cPlus]
  have unit (i : Free) : inner3 (t i) (t i) = 1 := hy.1 _
  have hn (i : Free) : inner3 (0,0,1) (t i) ≤ Mesh.cPlus := by
    rw [← a.1,hc]
    refine hy.2 0 (freeIndex i) ?_
    intro eq
    have h0 : 0 = i.val+2 := congrArg Fin.val eq
    omega
  have he (i : Free) : inner3 east (t i) ≤ Mesh.cPlus := by
    rw [← a.2,hc]
    refine hy.2 1 (freeIndex i) ?_
    intro eq
    have h1 : 1 = i.val+2 := congrArg Fin.val eq
    omega
  have hp (i j : Free) (ij : i ≠ j) : inner3 (t i) (t j) ≤ Mesh.cPlus := by
    rw [hc]
    refine hy.2 (freeIndex i) (freeIndex j) ?_
    intro eq
    have heq : i.val+2 = j.val+2 := congrArg Fin.val eq
    exact ij (Fin.ext (Nat.add_right_cancel heq))
  have proj (i : Free) : Mesh.Domain (projected y i) ∧ stereo (projected y i) = t i :=
    Mesh.project_domain (t i) (unit i) (hn i) (he i)
  refine ⟨⟨fun i => (proj i).1,?_,h⟩,fun i => (proj i).2.symm,?_⟩
  · intro i j ij
    rw [← chart_separation,(proj i).2,(proj j).2]
    exact hp i j ij
  · exact Mesh.covered_root t unit hn he hp

theorem match_relabel {R : Frame} (hr : R ∈ frames) (w : Packing) (ρ π : Order23)
    (hm : Matched (present R ρ w) π) : Matched w (π.trans ρ) := by
  obtain ⟨f,hf,Q,hQ,hits⟩ := hm
  refine ⟨f,hf,composed Q R,composed_mem hQ hr,?_⟩
  intro i
  unfold orient
  rw [composed_act]
  exact hits i

theorem coverage_of_subdivision (reps : Representatives) (trees : Subdivision)
    {x : Site → V} (box : ∀ j, |diff (flat x) j| ≤ 10^15) : Covered x := by
  intro y hy
  obtain ⟨w,hw,R,hR,ρ,a,m⟩ := reps y hy
  have feas := connectedComponentIn_subset (configs cap) y hw
  obtain ⟨hp,he,r,hr,f,hf⟩ := to_roots (present_feasible hR ρ feas) a m
  obtain ⟨π,hπ⟩ := trees r hr _ f hf hp _ a he
  exact ⟨π.trans ρ,matched_seed hw box (match_relabel hR w ρ π hπ)⟩

/-- Two separated obligations, neither depending on the unknown optimum.
    The lower bound, attainment and the common core then follow in Lean. -/
theorem reduce_to_marked_cover (reps : Representatives) (trees : Subdivision) :
    ∃ (c : ℝ) (z : Packing), Realization c z ∧ z ∈ configs c ∧ OptimalCore c z := by
  obtain ⟨c,z,hz,box,g⟩ := located_example
  exact ⟨c,z,hz,realized_feasible hz,
    global_of_coverage hz g (coverage_of_subdivision reps trees box)⟩

end Tammes23.Example
