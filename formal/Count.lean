import Components
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-! # Exactly twice 23 factorial connected components -/

noncomputable section
namespace Tammes23.Chamber
open Example (Packing configs Realization OptimalCore first22 Label)
set_option maxHeartbeats 2200000

def permutations : Indexing ≃ Equiv.Perm Label where
  toFun a := numbered.symm.trans a.perm
  invFun e := ⟨numbered.trans e⟩
  left_inv a := by
    cases a
    apply congrArg Indexing.mk
    ext i
    simp
  right_inv e := by ext i;simp

theorem component_count {Y : Type} [TopologicalSpace Y] (f : Parameters ≃ₜ Y) :
    Nat.card (ConnectedComponents Y) = 2 * Nat.factorial 23 := by
  obtain ⟨e⟩ := classify f
  have d := e.symm.trans (Equiv.prodCongr permutations (Equiv.refl Bool))
  rw [Nat.card_congr d,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_perm,Fintype.card_bool,Fintype.card_fin,Nat.mul_comm]

/-- The same value has the stated ball interpretation, seven optimal
    graphs, the product model, and exactly twice 23! labeled components. -/
theorem solution (trees : Tree.Forest) :
    ∃ (c r : ℝ) (z : Packing), Realization c z ∧ OptimalCore c z ∧
      RadiusDigits r ∧ cosine r=c ∧ Touching r (centers r z) ∧
      (∀ (s : ℝ) (p : Packing), Touching s p → s ≤ r) ∧
      (∀ y, Touching r (centers r y) ↔ y ∈ configs c) ∧
      Catalogue (first22 z) c ∧ Nonempty (Parameters ≃ₜ (configs c)) ∧
      Nat.card (ConnectedComponents (configs c)) = 2 * Nat.factorial 23 := by
  obtain ⟨c,z,h,opt,cat,⟨f⟩⟩ := all_configurations trees
  obtain ⟨attains,maximum,iff⟩ := maximum_radius h opt
  exact ⟨c,ballRadius c,z,h,opt,digits h,(ball_value h).2,attains,maximum,iff,cat,
    ⟨f⟩,component_count f⟩

end Tammes23.Chamber
