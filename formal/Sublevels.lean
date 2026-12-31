import Deformation

/-! # No extra components and no spurious local minima on the collar

The common nearest-point retraction and the component count below
hold at every threshold from the exact cosine through the rational
one used in the subdivision.
-/

noncomputable section
namespace Tammes23.Chamber
open scoped Topology
open Example (Site Packing Label first22 GrowthFor Realization OptimalCore configs cap configs_mono)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800

variable {c m : ℝ} {z : Packing}

theorem sublevel_classes (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (opt : OptimalCore c z)
    (lo : c≤m) (hi : m≤cap) :
    Nonempty (Keys ≃ ConnectedComponents (configs m)) := by
  have p := pyramid hx (located_cosine hz)
  have island := islands hz hx g p
  let point (k : Keys) : ↥(configs m) := ⟨_,configs_mono lo (island.attained k)⟩
  let a (k : Keys) := ConnectedComponents.mk (point k)
  have inj : Function.Injective a := by
    intro j k h
    have hm := ConnectedComponents.coe_eq_coe'.mp h
    apply island.distinct k j
    apply connectedComponentIn_mono _ (configs_mono (hi.trans (height_range hz).1))
    change (point j).val ∈ connectedComponentIn (configs m) (point k).val
    rw [connectedComponentIn_eq_image (point k).property]
    exact ⟨point j,hm,rfl⟩
  have surj : Function.Surjective a := by
    intro w
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe w
    obtain ⟨u,near⟩ := nearest_exists hz opt hx y.val
    have conn := near.connected hz hx opt hi y.property
    obtain ⟨v,hv,_,al⟩ := optimum_aligned opt near.1
    obtain ⟨s,rfl⟩ := assemble_surjective p (v:=⟨v,hv⟩) al
    obtain ⟨k,hk⟩ := sample_covers s
    have mem : (point k).val ∈ connectedComponentIn (configs m) y.val := by
      rw [connectedComponentIn_eq conn]
      exact connectedComponentIn_mono _ (configs_mono lo) (component_map (located_core hz) p hk)
    rw [connectedComponentIn_eq_image y.property] at mem
    obtain ⟨r,hr,he⟩ := mem
    have eq : r=point k := Subtype.ext he
    exact ⟨k,ConnectedComponents.coe_eq_coe'.mpr (eq ▸ hr)⟩
  exact ⟨Equiv.ofBijective a ⟨inj,surj⟩⟩

theorem sublevel_count (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (opt : OptimalCore c z)
    (lo : c≤m) (hi : m≤cap) :
    Nat.card (ConnectedComponents (configs m)) = 2 * Nat.factorial 23 := by
  obtain ⟨e⟩ := sublevel_classes hz hx g opt lo hi
  exact (Nat.card_congr e.symm).trans count_keys

/-- A uniform equivariant strong deformation, plus the full count and
    strict improvement in *every* neighborhood above the optimum. -/
theorem sublevels (trees : Tree.Forest) :
    ∃ (c : ℝ) (z : Packing) (P : TopLevel → Packing),
      Realization c z ∧ OptimalCore c z ∧ Deformation c P ∧
      (∀ m, c≤m → m≤cap →
        Nat.card (ConnectedComponents (configs m))=2 * Nat.factorial 23) ∧
      (∀ m, c<m → m≤cap → ∀ y ∈ configs m, ∀ U ∈ 𝓝 y,
        ∃ v ∈ U, ∃ a < m, v ∈ configs a) := by
  obtain ⟨a,u,h,box,g⟩ := Example.located_example
  have cover := Example.coverage_of_subdivision Example.representatives_exist
    (Tree.forest_valid trees) box
  have opt := Example.global_of_coverage h g cover
  obtain ⟨P,hp⟩ := deformation h box g opt
  refine ⟨a,u,P,h,opt,hp,fun _ lo hi => sublevel_count h box g opt lo hi,?_⟩
  intro m lo hi y hy _ hn
  exact hp.improves (y:=⟨y,configs_mono hi hy⟩) lo hi hy hn

end Tammes23.Chamber
