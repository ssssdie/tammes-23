import Orthogonal

/-! # The whole optimal set with the original labels retained

The parameter space is a finite discrete set of labelings, the full
orthogonal group (as orthonormal columns) and a closed two-simplex.
The proof uses a compact-to-Hausdorff continuous bijection.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Frame Axis Site Label Packing frames act configs isometry Realization OptimalCore first22)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6300

structure Indexing where
  perm : Slot ≃ Label

instance : TopologicalSpace Indexing := ⊥
instance : DiscreteTopology Indexing := ⟨rfl⟩
instance : Finite Indexing := Finite.of_injective (fun i : Indexing => (i.perm : Slot → Label))
  (fun ⟨_⟩ ⟨_⟩ h => congrArg Indexing.mk (Equiv.ext (congrFun h)))

abbrev Parameters := Indexing × OGroup × Bary

variable {X : Site → V} {c : ℝ}

def moving (p : Pyramid X c) (u : Bary) := ((homeo p).symm u).val
def assemble (p : Pyramid X c) (s : Parameters) : Packing := fun i =>
  act s.2.1.val (picture X (moving p s.2.2) (s.1.perm.symm i))

theorem assemble_at (p : Pyramid X c) (s : Parameters) (j : Slot) :
    assemble p s (s.1.perm j) = act s.2.1.val (picture X (moving p s.2.2) j) := by
  simp only [assemble,Equiv.symm_apply_apply]

theorem placement_unique (h : Core X c) (p : Pyramid X c) :
    Function.Injective (assemble p) := by
  rintro ⟨a,R,u⟩ ⟨b,Q,v⟩ he
  let e := a.perm.trans b.perm.symm
  have hh (i : Slot) : act R.val (picture X (moving p u) i) =
      act Q.val (picture X (moving p v) (e i)) := by
    rw [← assemble_at p (a,R,u) i,he]
    rfl
  have hg : SameGram X (moving p u) (moving p v) e := by
    intro i j
    rw [← isometry R.property,hh,hh,isometry Q.property]
  obtain ⟨fix,eq⟩ := unique_parameter h p ((homeo p).symm u) ((homeo p).symm v) e hg
  have heq : a.perm = b.perm := by
    apply Equiv.ext
    intro i
    have hi := congrArg b.perm (eq i)
    simpa only [e,Equiv.trans_apply,Equiv.apply_symm_apply] using hi
  have ua : a=b := by cases a;cases b;exact congrArg Indexing.mk heq
  have ur : R=Q := by
    apply Subtype.ext
    apply force_frame p
    intro i
    have hi := hh (some i)
    rw [eq] at hi
    exact hi
  exact Prod.ext ua (Prod.ext ur ((homeo p).symm.injective fix))

theorem assemble_feasible (h : Core X c) (p : Pyramid X c) (s : Parameters) :
    assemble p s ∈ configs c := by
  have hv := model_feasible h ((homeo p).symm s.2.2).property
  let ρ := s.1.perm.symm.trans numbered
  have hh : assemble p s = Example.present s.2.1.val ρ (model X (moving p s.2.2)) := by
    funext i
    simp only [assemble,Example.present,model,Function.comp_apply,ρ,Equiv.trans_apply,
      Equiv.symm_apply_apply]
  rw [hh]
  refine ⟨?_,?_⟩
  · intro i
    rw [Example.present,sq3,isometry s.2.1.property]
    exact hv.1 _
  · intro i j ij
    rw [Example.present,Example.present,isometry s.2.1.property]
    exact hv.2 _ _ (ρ.injective.ne ij)

theorem assemble_surjective (p : Pyramid X c) {y : Packing} {v : chamber X c}
    {f : Slot ≃ Label} (eq : Aligns X v.val y f) : ∃ s, assemble p s=y := by
  obtain ⟨R,hR,h⟩ := eq
  let s : Parameters := (⟨f⟩,⟨transpose R,transpose_mem hR⟩,homeo p v)
  refine ⟨s,?_⟩
  funext i
  change act (transpose R) (picture X (moving p (homeo p v)) (f.symm i)) = y i
  rw [moving,Homeomorph.symm_apply_apply,← h,Equiv.apply_symm_apply,undo hR]

theorem assemble_continuous (p : Pyramid X c) : Continuous (assemble p) := by
  apply continuous_prod_of_discrete_left.mpr
  intro label
  apply continuous_pi
  intro i
  have hr : Continuous (fun a : OGroup × Bary => a.1.val) := continuous_subtype_val.comp continuous_fst
  have hm : Continuous (fun a : OGroup × Bary => moving p a.2) :=
    continuous_subtype_val.comp ((homeo p).symm.continuous.comp continuous_snd)
  have hx : Continuous (fun a : OGroup × Bary => picture X (moving p a.2) (label.perm.symm i)) := by
    cases label.perm.symm i with
    | none => exact hm
    | some _ => exact continuous_const
  exact Example.act_cont hr hx

theorem product_space {z : Packing} (real : Realization c z) (opt : OptimalCore c z)
    (p : Pyramid (first22 z) c) :
    ∃ f : Parameters ≃ₜ (configs c), ∀ s, (f s).val = assemble p s := by
  have core := located_core real
  letI : CompactSpace OGroup := isCompact_iff_compactSpace.mp Example.frames_compact
  letI : CompactSpace (chamber (first22 z) c) :=
    isCompact_iff_compactSpace.mp (chamber_compact _ _)
  letI : CompactSpace Bary := (homeo p).compactSpace
  let g (s : Parameters) : configs c := ⟨_,assemble_feasible core p s⟩
  have hi : Function.Injective g := fun _ _ he => placement_unique core p (congrArg Subtype.val he)
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨v,hv,_,he⟩ := optimum_aligned opt y.property
    obtain ⟨s,hh⟩ := assemble_surjective p (v:=⟨v,hv⟩) he
    exact ⟨s,Subtype.ext hh⟩
  have con : Continuous g := (assemble_continuous p).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective g ⟨hi,hs⟩) con,fun _ => rfl⟩

theorem all_configurations (trees : Tree.Forest) :
    ∃ (c : ℝ) (z : Packing), Realization c z ∧ OptimalCore c z ∧
      Catalogue (first22 z) c ∧ Nonempty (Parameters ≃ₜ (configs c)) := by
  obtain ⟨c,z,real,box,growth⟩ := Example.located_example
  have cover := Example.coverage_of_subdivision Example.representatives_exist
    (Tree.forest_valid trees) box
  have opt := Example.global_of_coverage real growth cover
  have p := pyramid box (located_cosine real)
  obtain ⟨f,_⟩ := product_space real opt p
  exact ⟨c,z,real,opt,catalogue real opt p,⟨f⟩⟩

end Tammes23.Chamber
