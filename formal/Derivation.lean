import Matching

/-! # An integer calculus for a single position tree

No scheduling policy is imposed. A simultaneous batch is checked
entirely in its parent state. A branch line can be arbitrary: the two
closed alternatives include all feasible points on the line.
-/

noncomputable section
namespace Tammes23.Tree
open Grid
open Example (Free Planar Packing Anchors freeIndex Matched)
set_option maxHeartbeats 1800000

def opposite (w : Wall) : Wall := ⟨(-w.a.1,-w.a.2),-w.b⟩
theorem opposite_value (w : Wall) (x : P) : value (opposite w) x = -value w x := by
  simp only [opposite,value,level,normal,form,Int.cast_neg]; ring

def Batch (A B : State) := TagsOK A B ∧ ∀ i, B.box i = A.box i ∨
  ∃ s, Justified A i s ∧ Encloses (A.box i) (B.box i) s

def Child (A B : State) (i : Free) (w : Wall) :=
  TagsOK A B ∧ (∀ j, j ≠ i → B.box j=A.box j) ∧
  ∃ s, (Each (A.box i) fun v => entry s v ≤ test w v) ∧ Encloses (A.box i) (B.box i) s

/-- All hypotheses here are integer, incidence, or finite-set tests.
    A child is required to be valid whenever it is entered. -/
inductive Derives : State → Prop
  | missing {A m} (h : Missing A m) : Derives A
  | empty {A i s} (h : Justified A i s) (e : Trivial (A.box i) s) : Derives A
  | dual {A} (h : Dual A) : Derives A
  | hit {A} (h : LocalLeaf A) : Derives A
  | step {A B} (h : Batch A B) (ok : Checked B) (next : Derives B) : Derives A
  | fork {A B D i w} (l : Child A B i w) (r : Child A D i (opposite w))
      (b : Checked B) (d : Checked D) (left : Derives B) (right : Derives D) : Derives A

variable {A B : State} {p : Free → P}

theorem batch_valid (ok : Checked A) (hp : Planar p) (hs : Fits A p) (h : Batch A B) :
    Fits B p := by
  refine ⟨?_,valid_tags ok hp hs h.1⟩
  intro i
  rcases h.2 i with same|⟨s,hj,keep⟩
  · rw [same]; exact hs.1 _
  obtain ⟨g,hg,lb,feas⟩ := justified_valid ok hp hs hj
  exact trim_valid (ok i) (hs.1 i) hg lb feas keep

theorem child_valid (ok : Checked A) (hp : Planar p) (hs : Fits A p)
    {i : Free} {w : Wall} (h : Child A B i w) (feas : value w (p i) ≤ 0) : Fits B p := by
  obtain ⟨tags,other,s,lb,keep⟩ := h
  refine ⟨?_,valid_tags ok hp hs tags⟩
  intro j
  by_cases he : j=i
  · subst j
    apply trim_valid (ok i) (hs.1 i) (g:=value w) (affine_concave _ _) _ feas keep
    intro v hv
    rw [value_at]
    exact_mod_cast lb.on hv
  rw [other j he]
  exact hs.1 _

theorem derivation_valid (proof : Derives A) (hp : Planar p) {y : Packing} (a : Anchors y)
    (he : ∀ i, y (freeIndex i) = stereo (p i)) :
    Checked A → Fits A p → ∃ π, Matched y π := by
  induction proof with
  | missing h =>
    intro ok hs
    exact (not_missing ok hp hs h).elim
  | @empty A i s h e =>
    intro ok hs
    obtain ⟨g,hg,lb,feas⟩ := justified_valid ok hp hs h
    exact (empty_valid (ok i) (hs.1 i) hg lb feas e).elim
  | dual h =>
    intro ok hs
    exact (dual_valid ok hp hs h).elim
  | hit h =>
    intro ok hs
    exact local_valid ok hs a he h
  | step h valid _ ih =>
    intro ok hs
    exact ih valid (batch_valid ok hp hs h)
  | @fork A B D i w l r b d _ _ ihl ihr =>
    intro ok hs
    rcases le_total (value w (p i)) 0 with h|h
    · exact ihl b (child_valid ok hp hs l h)
    · exact ihr d (child_valid ok hp hs r (by rw [opposite_value]; exact neg_nonpos.mpr h))

end Tammes23.Tree
