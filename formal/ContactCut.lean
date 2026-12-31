import TurnMotion

/-! # Every cut has a contact; every vertex has two neighbors

The extrema are taken over the whole fixed level, avoiding any
regularity assumption on an assembly of contact circles.
-/

noncomputable section
namespace Tammes23.Example
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

open scoped Classical in
def rotateSome (s : Set Label) (u : V) (w : Packing) (t : ℝ) (i : Label) :=
  if i ∈ s then spin u t (w i) else w i

theorem some_zero (s : Set Label) (u : V) (w : Packing) : rotateSome s u w 0 = w := by
  classical
  funext i
  simp [rotateSome,spin_zero]

theorem some_cont (s : Set Label) (u : V) (w : Packing) : Regular (rotateSome s u w) := by
  classical
  have cont : Continuous (rotateSome s u w) := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ s
    · simpa only [rotateSome,if_pos h] using spin_cont u (w i)
    · simp only [rotateSome,if_neg h]
      exact continuous_const
  exact Eventually.of_forall fun _ => cont.continuousAt

theorem some_unit (s : Set Label) (u : V) {w : Packing} (hu : spherical w) (t : ℝ) :
    spherical (rotateSome s u w t) := by
  classical
  intro i
  unfold sq3 rotateSome
  split
  · rw [spin_dot];exact hu i
  · exact hu i

theorem some_gain {s : Set Label} {u : V} {w : Packing} {a b : Label}
    (ha : a ∉ s) (hb : b ∈ s) (hi : Improves u (w a) (w b)) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → inner3 (w a) (w b) <
      inner3 (rotateSome s u w t a) (rotateSome s u w t b) := by
  classical
  simpa only [rotateSome,if_neg ha,if_pos hb] using hi

variable {G : Network} {S : Set Packing}

theorem Level.cut (l : Level G S) (s : Set Label) {a b : Label} (ha : a ∉ s) (hb : b ∈ s) :
    ∃ i ∈ s, ∃ j ∉ s, G i j := by
  classical
  by_contra! bad
  obtain ⟨w,hw,high⟩ := l.farthest_dot a b
  have hu := (l.good hw).1
  have ne : a ≠ b := fun h => ha (h.symm ▸ hb)
  obtain ⟨u,hi⟩ := rotate_closer (hu a) (hu b) (((l.good hw).2 a b ne).trans_lt cap_lt)
  apply no_gain l hw high _ (some_zero s u w) (some_cont s u w) _ (some_gain ha hb hi)
  apply Eventually.of_forall
  intro t
  refine ⟨some_unit s u hu t,?_⟩
  intro i j hij
  have he := (l.exact_edges w hw i j).mp hij
  unfold link rotateSome
  split_ifs with h₁ h₂ h₃
  · rw [spin_dot]; exact he
  · exact False.elim (bad i h₁ j h₂ hij)
  · exact False.elim (bad j h₃ i h₁ (l.symm hij))
  · exact he

theorem Level.another (l : Level G S) {q p : Label} (h : G q p) :
    ∃ i, i ≠ p ∧ G q i := by
  classical
  have qp : q ≠ p := fun he => l.irrefl p (he ▸ h)
  by_contra! lone
  have other : ∃ a : Label, a ∉ ({q,p} : Set Label) := by
    by_cases h0 : (0:Label) ∈ ({q,p} : Set Label)
    · by_cases h1 : (1:Label) ∈ ({q,p} : Set Label)
      · refine ⟨2,?_⟩
        simp only [mem_insert_iff,mem_singleton_iff] at h0 h1 ⊢
        intro h2
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
          rcases h2 with h2 | h2 <;> grind
      · exact ⟨1,h1⟩
    · exact ⟨0,h0⟩
  obtain ⟨a,ha⟩ := other
  obtain ⟨r,hr,b,hb,hrb⟩ := l.cut {q,p} ha (show p ∈ ({q,p} : Set Label) by simp)
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hr hb
  have hpb : G p b := by
    rcases hr with rfl|rfl
    · exact False.elim (lone b hb.2 hrb)
    · exact hrb
  obtain ⟨w,hw,high⟩ := l.farthest_dot b q
  have hu := (l.good hw).1
  obtain ⟨u,fix,hi⟩ := circle_closer (hu p) (hu b) (hu q)
    ((l.exact_edges w hw _ _).mp hpb) ((l.exact_edges w hw _ _).mp (l.symm h))
    (((l.good hw).2 b q hb.1).trans_lt cap_lt)
  have hsame (i : Label) (hi' : G q i) : i = p := by
    by_contra ne
    exact lone i ne hi'
  apply no_gain l hw high _ (some_zero {q} u w) (some_cont {q} u w) _
    (some_gain (by simpa using hb.1) (mem_singleton q) hi)
  apply Eventually.of_forall
  intro t
  refine ⟨some_unit _ _ hu _,?_⟩
  intro i j hij
  have he := (l.exact_edges w hw _ _).mp hij
  unfold link rotateSome
  simp only [mem_singleton_iff]
  split_ifs with hi' hj' hj'
  · rw [spin_dot]; exact he
  · have h1 : j=p := hsame _ (hi' ▸ hij)
    rw [h1,← fix t,spin_dot]
    rw [← h1]; exact he
  · have h1 : i=p := hsame _ (l.symm (hj' ▸ hij))
    rw [h1,← fix t,spin_dot]
    rw [← h1]; exact he
  · exact he

theorem Level.two (l : Level G S) (q : Label) : ∃ p r, G q p ∧ G q r ∧ p ≠ r := by
  have h : ∃ a : Label, a ≠ q := by
    by_cases h0 : (0:Label) = q
    · exact ⟨1,by rw [← h0]; decide⟩
    · exact ⟨0,h0⟩
  obtain ⟨a,ha⟩ := h
  obtain ⟨i,hi,p,_,hip⟩ := l.cut {q} (show a ∉ ({q} : Set Label) from ha) (mem_singleton q)
  obtain rfl := mem_singleton_iff.mp hi
  obtain ⟨r,hr,hqr⟩ := l.another hip
  exact ⟨p,r,hip,hqr,hr.symm⟩

end Tammes23.Example
