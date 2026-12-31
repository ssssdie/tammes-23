import Picture

/-! # Formal statement of the optimal value and all equality cases

The only input external to Lean is a family of finite integer
derivations, one per occupied root. Exact coordinates, their contact
equations, the topology of the chamber and every graph comparison
are proved here, not assumed as numerical hypotheses.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Packing configs Realization OptimalCore first22)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

def SameGram (X : Site → V) (u v : V) (e : Equiv.Perm Slot) := ∀ i j,
  inner3 (picture X u i) (picture X u j) = inner3 (picture X v (e i)) (picture X v (e j))

variable {X : Site → V} {c : ℝ}

theorem unique_parameter (h : Core X c) (p : Pyramid X c)
    (u v : chamber X c) (e : Equiv.Perm Slot) (eq : SameGram X u.val v.val e) :
    u=v ∧ ∀ i, e i=i := by
  have hg : Preserves (zeros (coords p u)) (zeros (coords p v)) e := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    rw [picture_graph h p u,picture_graph h p v,eq i j]
  have fix := (seven_distinct (zeros_proper _) (zeros_proper _) hg).1
  refine ⟨Subtype.ext (p.unique _ _ ?_),fix⟩
  intro i
  have hh := eq (some (support i)) none
  rw [fix,fix] at hh
  exact hh

structure Catalogue (X : Site → V) (c : ℝ) : Prop where
  triangle : Triangle X c
  realizes : ∀ v ∈ chamber X c, model X v ∈ configs c
  exhausts : ∀ y ∈ configs c, ∃ v ∈ chamber X c, ∃ f, Aligns X v y f
  unique : ∀ u v : chamber X c, ∀ e, SameGram X u.val v.val e → u=v ∧ ∀ i, e i=i
  count : patterns.card = 7
  attained : ∀ s ∈ patterns, ∃ y ∈ configs c, IsGraph y c s
  only : ∀ y ∈ configs c, ∃ s ∈ patterns, IsGraph y c s
  inequivalent : ∀ s ∈ patterns, ∀ t ∈ patterns, ∀ e, Preserves s t e → s=t

theorem catalogue {z : Packing} (h : Realization c z) (opt : OptimalCore c z)
    (p : Pyramid (first22 z) c) : Catalogue (first22 z) c := by
  have core := located_core h
  refine ⟨triangle_of_pyramid p,fun _ hv => model_feasible core hv,fun _ hy => optimum_aligned opt hy,
    unique_parameter core p,masks.1,?_,?_,fun _ hs _ ht _ e => (seven_distinct hs ht e).2⟩
  · intro s hs
    obtain ⟨u,hu⟩ := all_zeros hs
    obtain ⟨v,hv⟩ := coords_surjective p u
    rw [← hu,← hv]
    exact ⟨_,model_feasible core v.property,actual_graph core p v (model_aligned _ _)⟩
  · intro y hy
    obtain ⟨v,hv,_,ha⟩ := optimum_aligned opt hy
    exact ⟨_,zeros_proper _,actual_graph core p ⟨v,hv⟩ ha⟩

/-- Every real configuration of 23 unit vectors satisfies the optimal
    lower bound on its maximum cosine. The admissible extra points of
    the displayed core form a closed triangle, one per equivalence class.
    Each of the seven specified contact graphs occurs and no others do. -/
theorem tammes23 (trees : Tree.Forest) :
    ∃ (c : ℝ) (z : Packing), Realization c z ∧ z ∈ configs c ∧ OptimalCore c z ∧
      Catalogue (first22 z) c := by
  obtain ⟨c,z,real,box,growth⟩ := Example.located_example
  have cover := Example.coverage_of_subdivision Example.representatives_exist
    (Tree.forest_valid trees) box
  have opt := Example.global_of_coverage real growth cover
  exact ⟨c,z,real,Example.realized_feasible real,opt,
    catalogue real opt (pyramid box (located_cosine real))⟩

end Tammes23.Chamber
