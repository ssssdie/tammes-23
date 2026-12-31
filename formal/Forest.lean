import Derivation

/-! # The only external hypothesis for the global bound is discrete

For each required rank there must be an ordering of its occupied cells
and a finite derivation from an enclosing initial state. No hypothesis
about a real packing, an optimum, a graph, or continuity remains.
-/

noncomputable section
namespace Tammes23.Tree
open Grid Finset
open Example (Free Planar Packing Label Order23 Anchors freeIndex Matched present standard
  standard_mem act_standard match_relabel Subdivision OptimalCore Realization configs)
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def Enters (C : Cell) (i : Fin 28) : Prop :=
  ∀ k ∈ (Mesh.polygons.get i).ids, ∀ j, 0 ≤ test (C.w j) (Mesh.point k)

def Root (rank : ℕ) : Prop :=
  ∃ g : Free → Fin 28, Function.Injective g ∧ Mesh.unpack 0 28 21 rank = Mesh.occupied g ∧
  ∃ A : State, A.tags=∅ ∧ (∀ i, Enters (A.box i) (g i)) ∧ Checked A ∧ Derives A

def Forest : Prop := ∀ rank < 1184040, Root rank

theorem initial_valid {C : Cell} {i : Fin 28} {x : P} (h : Enters C i)
    (hc : Mesh.Contains Mesh.point (Mesh.polygons.get i) x) : Holds C x := by
  obtain ⟨l,hl,w,hw⟩ := hc
  intro j
  have hv (a : Fin 3) : 0 ≤ value (C.w j) (Mesh.loc Mesh.point (l a)) := by
    unfold Mesh.loc
    rw [value_at]
    exact_mod_cast h _ (hl a) _
  have hs := avg_le hw.pos hv
  simp only [value,level,mul_add,sum_add_distrib,avg_form hw,avg_const hw.total] at hs
  exact hs

theorem sort_labels {f g : Free → Fin 28} (hf : Function.Injective f)
    (hg : Function.Injective g) (eq : Mesh.occupied f = Mesh.occupied g) :
    ∃ σ : Equiv.Perm Free, ∀ i, f (σ i) = g i := by
  have mem {a b : Free → Fin 28} (he : Mesh.occupied a = Mesh.occupied b) (i : Free) :
      ∃ j, a j = b i := by
    have hi : (b i).val ∈ Mesh.occupied a := by
      rw [he]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    exact ⟨j,Fin.ext hj⟩
  choose s hs using mem eq
  have hi : Function.Injective s := by
    intro i j he
    exact hg (by rw [← hs,← hs,he])
  have hu : Function.Surjective s := by
    intro i
    obtain ⟨j,hj⟩ := mem eq.symm i
    exact ⟨j,hf ((hs j).trans hj)⟩
  exact ⟨Equiv.ofBijective s ⟨hi,hu⟩,hs⟩

def extend (σ : Equiv.Perm Free) (i : Label) : Label :=
  if _ : 2 ≤ i.val then freeIndex (σ ⟨i.val-2,by omega⟩) else i

theorem extend_free (σ : Equiv.Perm Free) (i : Free) :
    extend σ (freeIndex i) = freeIndex (σ i) := by
  simp [extend,freeIndex]

theorem extend_inv (σ : Equiv.Perm Free) : Function.LeftInverse (extend σ.symm) (extend σ) := by
  intro i
  by_cases h : 2 ≤ i.val
  · have e : i = freeIndex ⟨i.val-2,by omega⟩ := Fin.ext (Nat.sub_add_cancel h).symm
    rw [e,extend_free,extend_free,Equiv.symm_apply_apply]
  simp [extend,h]

def liftOrder (σ : Equiv.Perm Free) : Order23 :=
  ⟨extend σ,extend σ.symm,extend_inv σ,extend_inv σ.symm⟩

theorem planar_perm {p : Free → P} (hp : Planar p) (σ : Equiv.Perm Free) :
    Planar (p ∘ σ) := by
  obtain ⟨h1,h2,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := hp
  refine ⟨fun i => h1 _,fun i j he => h2 _ _ (σ.injective.ne he),⟨σ.symm i,?_⟩,
    ⟨σ.symm j,?_⟩,⟨σ.symm k,?_⟩⟩ <;> simp only [Function.comp_apply,Equiv.apply_symm_apply]
  · exact hi
  · exact hj
  · exact hk

theorem forest_valid (trees : Forest) : Subdivision := by
  intro rank hr p f occ hp y a he
  obtain ⟨g,hg,eq,A,empty,ent,ok,proof⟩ := trees rank hr
  obtain ⟨σ,hσ⟩ := sort_labels occ.1 hg (occ.2.1.symm.trans eq)
  have fit : Fits A (p ∘ σ) := by
    constructor
    · intro i
      apply initial_valid (ent i)
      rw [← hσ]
      exact occ.2.2 _
    · simp [empty]
  let ρ := liftOrder σ
  have act (i : Label) : present standard ρ y i = y (extend σ i) := act_standard _
  have ha : Anchors (present standard ρ y) := by
    unfold Anchors
    rw [act,act]
    exact a
  have hf (i : Free) : present standard ρ y (freeIndex i) = stereo ((p ∘ σ) i) := by
    rw [act,extend_free,he];rfl
  obtain ⟨π,hπ⟩ := derivation_valid proof (planar_perm hp σ) ha hf ok fit
  exact ⟨π.trans ρ,match_relabel standard_mem y ρ π hπ⟩

/-- End-to-end implication, with the finite integer forest as the sole input. -/
theorem optimum_of_forest (trees : Forest) :
    ∃ (c : ℝ) (z : Packing), Realization c z ∧ z ∈ configs c ∧ OptimalCore c z :=
  Example.optimum_of_subdivision (forest_valid trees)

end Tammes23.Tree
