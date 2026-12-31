import StarData

/-! # Exhaustion by joining compatible stars

A rule specifies a submask of coordinates and all allowed settings of those
bits. Theorems below prove completeness and soundness of the list construction
for any family of such rules. The numerical specialization is in StarProof.
-/

namespace Tammes23.Stars

structure Rule where
  scope : ℕ
  choices : List ℕ

def used : List Rule → ℕ
  | [] => 0
  | a :: l => a.scope ||| used l

def extend (a : Rule) (u m : ℕ) : List ℕ :=
  (a.choices.filter fun t => (t &&& u) == (m &&& a.scope)).map fun t => t ||| m

def assemble : List Rule → List ℕ
  | [] => [0]
  | a :: l => (assemble l).flatMap (extend a (used l))

def Valid (l : List Rule) : Prop :=
  ∀ r ∈ l, ∀ x ∈ r.choices, x &&& r.scope = x

def Fits (l : List Rule) (x : ℕ) : Prop :=
  x &&& used l = x ∧ ∀ a ∈ l, x &&& a.scope ∈ a.choices

theorem covered_bits {l : List Rule} {a : Rule} (ha : a ∈ l) :
    used l &&& a.scope = a.scope := by
  induction l with
  | nil => simp at ha
  | cons r l ih =>
    rw [used]
    rcases List.mem_cons.mp ha with h | h
    · subst r
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and,Nat.testBit_or]
      cases a.scope.testBit i <;> simp
    · rw [Nat.and_distrib_right, ih h]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and,Nat.testBit_or]
      cases a.scope.testBit i <;> simp

theorem join_left {a b s t : ℕ} (ha : a &&& s = a) (h : b &&& s = a &&& t) :
    (a ||| b) &&& s = a := by
  rw [Nat.and_distrib_right, ha, h]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_or]
  cases a.testBit i <;> simp

theorem covered_project {l : List Rule} {x : ℕ}
    (h : ∀ a ∈ l, x &&& a.scope ∈ a.choices) :
    x &&& used l ∈ assemble l := by
  induction l with
  | nil => simp [used,assemble]
  | cons a l ih =>
    rw [assemble,used]
    refine List.mem_flatMap.mpr ⟨_,ih (fun r hr => h r (List.mem_cons_of_mem _ hr)),?_⟩
    apply List.mem_map.mpr
    refine ⟨x &&& a.scope, List.mem_filter.mpr ⟨h a (by simp),?_⟩,?_⟩
    · apply beq_iff_eq.mpr
      rw [Nat.and_assoc,Nat.and_assoc,Nat.and_comm a.scope]
    · exact (Nat.and_or_distrib_left _ _ _).symm

theorem assembled_fits {l : List Rule} {x : ℕ} (h : Valid l)
    (hx : x ∈ assemble l) : Fits l x := by
  induction l generalizing x with
  | nil =>
    simp only [assemble,List.mem_singleton] at hx
    subst x
    simp [Fits,used]
  | cons a l ih =>
    rw [assemble] at hx
    obtain ⟨m,hm,hext⟩ := List.mem_flatMap.mp hx
    obtain ⟨t,hsel,rfl⟩ := List.mem_map.mp hext
    obtain ⟨ht,hagree⟩ := List.mem_filter.mp hsel
    have he := beq_iff_eq.mp hagree
    obtain ⟨htail,hfit⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) hm
    have hleft := join_left (h a (by simp) t ht) he.symm
    have hright : (t ||| m) &&& used l = m := by
      rw [Nat.or_comm]
      exact join_left htail he
    refine ⟨?_,?_⟩
    · rw [used,Nat.and_or_distrib_left,hleft,hright]
    · intro r hr
      rcases List.mem_cons.mp hr with hh | hh
      · subst r; rwa [hleft]
      · have hh' : (t ||| m) &&& r.scope = m &&& r.scope := by
          calc
            _ = (t ||| m) &&& (used l &&& r.scope) := by rw [covered_bits hh]
            _ = _ := by rw [← Nat.and_assoc,hright]
        exact hh'.symm ▸ hfit r hh

theorem assembly_exact (l : List Rule) (h : Valid l) (x : ℕ) :
    x ∈ assemble l ↔ Fits l x := by
  refine ⟨assembled_fits h,fun hx => ?_⟩
  exact hx.1 ▸ covered_project hx.2

end Tammes23.Stars
