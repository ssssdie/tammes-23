import ProperFrames

/-! # What does, and what does not, need the exhaustive search?

Unconditionally there are at least 2 · 23! connected components of
the stated type, each realizing all seven graphs. Even at the larger
threshold none merge or contain a better packing. The integer forest
is needed to prove exhaustion at the optimal threshold.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Packing first22 error configs GrowthFor Realization OptimalCore)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000

abbrev Keys := Indexing × Bool

theorem count_keys : Nat.card Keys=2 * Nat.factorial 23 := by
  rw [Nat.card_congr (Equiv.prodCongr permutations (Equiv.refl Bool)),
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_perm,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm]

structure Islands (c : ℝ) (X : Site → V) (f : Keys → Packing) : Prop where
  count : Nat.card Keys=2 * Nat.factorial 23
  attained : ∀ k, f k ∈ configs c
  distinct : ∀ k j, f j ∈ connectedComponentIn (configs (c+allowed)) (f k) → j=k
  isolated : ∀ k, ∀ y ∈ connectedComponentIn (configs (c+allowed)) (f k),
    ∀ t : ℝ, y ∈ configs t → c≤t ∧ error X (order k.1) y ≤ 18000*(t-c)
  type : ∀ k, Nonempty ((SOGroup × Bary) ≃ₜ (connectedComponentIn (configs c) (f k)))
  seven : patterns.card=7
  different : ∀ s ∈ patterns, ∀ t ∈ patterns, ∀ e, Preserves s t e → s=t
  realizes : ∀ k, ∀ s ∈ patterns,
    ∃ y ∈ connectedComponentIn (configs c) (f k), IsGraph y c s
  only : ∀ k, ∀ y ∈ connectedComponentIn (configs c) (f k), ∃ s ∈ patterns, IsGraph y c s

variable {z : Packing} {c : ℝ}

theorem islands (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (p : Pyramid (first22 z) c) :
    Islands c (first22 z) (assemble p ∘ sample) := by
  have h := located_core hz
  refine ⟨count_keys,fun _ => assemble_feasible h p _,
    fun _ _ hh => sample_distinct _ _ (no_merger hz hx g p hh),?_,
    piece_homeo hz hx g p,masks.1,fun _ hs _ ht _ e => (seven_distinct hs ht e).2,
    fun _ _ hs => graph_in_each h p _ hs,?_⟩
  · intro k y hy t ht
    have le : c≤c+allowed := le_add_of_nonneg_right (by norm_num [allowed])
    have start := aligned_zero (a:=(sample k).1) (assembled_aligned p (sample k))
    have hb := collar hz g isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn (Example.configs_mono le (assemble_feasible h p (sample k)))) start hy
    exact ⟨(hb.2 t ht).1,(hb.2 t ht).2.1⟩
  · intro k y hy
    obtain ⟨a,rfl⟩ := whole_piece hz hx g p k hy
    let t := onePiece k a
    exact ⟨_,zeros_proper _,actual_graph h p ((homeo p).symm t.2.2) (assembled_aligned p t)⟩

/-- This theorem has no hypothesis, including no subdivision hypothesis. -/
theorem certified_islands :
    ∃ (c : ℝ) (z : Packing) (f : Keys → Packing), Realization c z ∧
      Triangle (first22 z) c ∧ Islands c (first22 z) f := by
  obtain ⟨c,z,h,box,g⟩ := Example.located_example
  have p := pyramid box (located_cosine h)
  exact ⟨c,z,_,h,triangle_of_pyramid p,islands h box g p⟩

/-- No additional component occurs at equality, subject to the forest. -/
theorem exhaustive_islands (trees : Tree.Forest) :
    ∃ (c : ℝ) (z : Packing) (f : Keys → Packing), Realization c z ∧
      OptimalCore c z ∧ Catalogue (first22 z) c ∧ Islands c (first22 z) f ∧
      (∀ y ∈ configs c, ∃! k, y ∈ connectedComponentIn (configs c) (f k)) := by
  obtain ⟨c,z,h,box,g⟩ := Example.located_example
  have p := pyramid box (located_cosine h)
  have cover := Example.coverage_of_subdivision Example.representatives_exist
    (Tree.forest_valid trees) box
  have opt := Example.global_of_coverage h g cover
  have isl := islands h box g p
  refine ⟨c,z,_,h,opt,catalogue h opt p,isl,?_⟩
  intro y hy
  obtain ⟨v,hv,_,a⟩ := optimum_aligned opt hy
  obtain ⟨s,rfl⟩ := assemble_surjective p (v:=⟨v,hv⟩) a
  obtain ⟨k,hk⟩ := sample_covers s
  have mem : s ∈ connectedComponent (sample k) := by
    rw [← connectedComponent_eq hk];exact mem_connectedComponent
  have hs := component_map (located_core h) p mem
  refine ⟨k,hs,?_⟩
  intro j hj
  apply isl.distinct k j
  apply connectedComponentIn_mono _ (Example.configs_mono (le_add_of_nonneg_right
    (by norm_num [allowed] : 0≤allowed)))
  simp only [Function.comp_apply] at hj ⊢
  rw [connectedComponentIn_eq hs,← connectedComponentIn_eq hj]
  exact mem_connectedComponentIn (isl.attained j)

end Tammes23.Chamber
