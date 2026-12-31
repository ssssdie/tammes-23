import GraphTypes

/-! # From a core and its chamber to the actual labeled packings

A slot is either a specified position of the core or the remaining
free position. All comparisons are made on actual Gram entries.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Axis Site Packing Label Frame frames act isometry Realization OptimalCore
  UnitTuple Below first22 configs swap_pair Order23)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def label : Slot → Label
  | none => 22
  | some i => Tree.embed i

def slot (i : Label) : Slot := if h : i.val<22 then some ⟨i.val,h⟩ else none
def numbered : Slot ≃ Label :=
  ⟨label,slot,by intro i;cases i with
    | none => rfl
    | some i => simp [label,slot,Tree.embed,i.isLt],
    by intro i;by_cases h : i.val<22
       · simp [slot,h,label,Tree.embed]
       · simp only [slot,dif_neg h,label];exact Fin.ext (by change 22 = i.val;omega)⟩

def picture (X : Site → V) (v : V) : Slot → V
  | none => v
  | some i => X i

def model (X : Site → V) (v : V) : Packing := picture X v ∘ numbered.symm

def Aligns (X : Site → V) (v : V) (y : Packing) (f : Slot ≃ Label) :=
  ∃ R ∈ frames, ∀ i, act R (y (f i)) = picture X v i

def IsGraph (y : Packing) (c : ℝ) (s : Mask) :=
  ∃ f : Slot ≃ Label, ∀ i j, graph s i j=true ↔ inner3 (y (f i)) (y (f j))=c

structure Core (X : Site → V) (c : ℝ) : Prop where
  lt : c<1
  unit : UnitTuple X
  below : Below X c
  edges : ∀ i j, adj i j=true ↔ inner3 (X i) (X j) = c

variable {X : Site → V} {z : Packing} {c : ℝ}

theorem located_core (h : Realization c z) : Core (first22 z) c := by
  have lt : c<1 := by linarith only [h.2.1]
  have hu : UnitTuple (first22 z) := fun i => h.2.2.1 (Tree.embed i)
  have edge (i j : Site) (ij : i<j) :
      (i.val,j.val) ∈ Example.contacts ↔ inner3 (first22 z i) (first22 z j) = c := by
    have hh := h.2.2.2 (Tree.embed i) (Tree.embed j) (show Tree.embed i < Tree.embed j from ij)
    change (if (i.val,j.val) ∈ Example.contacts then inner3 (first22 z i) (first22 z j)=c
      else inner3 (first22 z i) (first22 z j)<c-1/10^6) at hh
    split at hh
    · exact iff_of_true (by assumption) hh
    · exact iff_of_false (by assumption) (by linarith)
  refine ⟨lt,hu,Example.chosen_below (Example.realized_feasible h) (Equiv.refl _),?_⟩
  intro i j
  rcases lt_trichotomy i j with ij|ij|ij
  · rw [adj,if_pos ij,decide_eq_true_eq]
    exact edge _ _ ij
  · subst j
    have eq : inner3 (first22 z i) (first22 z i) = 1 := hu _
    simp [adj,eq,lt.ne']
  · rw [adj,if_neg ij.not_gt,if_pos ij,decide_eq_true_eq,swap_pair]
    exact edge _ _ ij

theorem model_feasible (h : Core X c) {v : V} (hv : v ∈ chamber X c) :
    model X v ∈ configs c := by
  constructor
  · intro i
    unfold model Function.comp
    cases numbered.symm i with
    | none => exact hv.1
    | some j => exact h.unit j
  intro i j ij
  have ne := numbered.symm.injective.ne ij
  unfold model Function.comp
  generalize numbered.symm i = a at *
  generalize numbered.symm j = b at *
  cases a with
  | none =>
    cases b with
    | none => contradiction
    | some b => rw [swap_pair];exact hv.2 b
  | some a =>
    cases b with
    | none => exact hv.2 a
    | some b => exact h.below a b (fun eq => ne (congrArg some eq))

theorem model_aligned (X : Site → V) (v : V) : Aligns X v (model X v) numbered := by
  refine ⟨Example.standard,Example.standard_mem,?_⟩
  intro i
  simp [model,Example.act_standard]

theorem optimum_aligned (h : OptimalCore c z) {y : Packing} (hy : y ∈ configs c) :
    ∃ v ∈ chamber (first22 z) c, ∃ f, Aligns (first22 z) v y f := by
  obtain ⟨π,R,hR,eq⟩ := h.2.2 y hy
  let f := numbered.trans π
  let v := act R (y (f none))
  have e (i : Site) : first22 z i = act R (y (f (some i))) := congrFun eq i
  refine ⟨v,⟨?_,?_⟩,f,R,hR,?_⟩
  · unfold sq3 v
    rw [isometry hR]
    exact hy.1 _
  · intro i
    rw [e]
    unfold v
    rw [isometry hR]
    exact hy.2 _ _ (f.injective.ne (Option.some_ne_none _))
  · intro i
    cases i with
    | none => rfl
    | some i => exact (e i).symm

theorem picture_graph (h : Core X c) (p : Pyramid X c) (v : chamber X c) (i j : Slot) :
    graph (zeros (coords p v)) i j = true ↔ inner3 (picture X v.val i) (picture X v.val j) = c := by
  have link (k : Site) : links (zeros (coords p v)) k = true ↔ inner3 (X k) v.val = c := by
    rw [links,decide_eq_true_eq]
    constructor
    · rintro ⟨m,hm,rfl⟩
      exact (coords_zero _ _ _).mp ((zero_mem _ _).mp hm)
    · intro eq
      by_contra! bad
      have hi (m : Axis) : k ≠ support m := by
        intro hh
        subst k
        exact bad m ((zero_mem _ _).mpr ((coords_zero _ _ _).mpr eq)) rfl
      exact (all_quiet p v _ hi).ne eq
  cases i with
  | none =>
    cases j with
    | none =>
      have eq : inner3 v.val v.val=1 := v.property.1
      simp [graph,picture,eq,h.lt.ne']
    | some j => rw [swap_pair];exact link j
  | some i =>
    cases j with
    | none => exact link i
    | some j => exact h.edges i j

theorem actual_graph (h : Core X c) (p : Pyramid X c) (v : chamber X c)
    {y : Packing} {f : Slot ≃ Label} (a : Aligns X v.val y f) :
    IsGraph y c (zeros (coords p v)) := by
  obtain ⟨R,hR,eq⟩ := a
  refine ⟨f,?_⟩
  intro i j
  rw [picture_graph h p v,← eq,← eq,isometry hR]

end Tammes23.Chamber
