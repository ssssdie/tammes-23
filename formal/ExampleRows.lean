import ExampleBox

/-! # Kernel tests for the concrete quadratic system

A signed code stands for an affine coordinate or its negative; zero
stands for zero. Swapping endpoints and changing both third-coordinate
signs preserve the dot product. These two operations account for the
redundant equations, with no approximate equality tests.
-/

noncomputable section
namespace Tammes23.Example
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

def scalar (j : ℤ) : Aff :=
  let entry := proposals.getD (j.natAbs-1) (0,[])
  ⟨j.sign*entry.1,fun i => j.sign*(entry.2.getD i.val 0)⟩

def code (i : ℕ) : Code := codes.getD i (0,0,0)
def unpack (p : Code) : Triple := (scalar p.1,scalar p.2.1,scalar p.2.2)
def one : Aff := ⟨10^50,fun _ => 0⟩
def target (i j : ℕ) : Aff := if i=j then one else scalar 55
def pair (k : Idx) : Pair := independentRows.getD k.val (0,0)
def equation (i j : ℕ) : Eqn := ⟨unpack (code i),unpack (code j),target i j⟩
def rows (k : Idx) := equation (pair k).1 (pair k).2

def mirror (p : Code) : Code := (p.1,p.2.1,-p.2.2)
abbrev EquivalentCodes (a b x y : Code) :=
  (a=x ∧ b=y) ∨ (a=y ∧ b=x) ∨
  (a=mirror x ∧ b=mirror y) ∨ (a=mirror y ∧ b=mirror x)
abbrev Witness (i j : ℕ) (p : Pair) :=
  (i=j ↔ p.1=p.2) ∧ EquivalentCodes (code i) (code j) (code p.1) (code p.2)

theorem sizes : proposals.length = 55 ∧ (∀ r ∈ proposals, r.2.length = 55) ∧
    codes.length = 23 ∧ independentRows.length = 55 ∧ contacts.length = 45 ∧
    contacts.Nodup ∧ ∀ p ∈ contacts, p.1 < p.2 ∧ p.2 < 23 := by decide +kernel

theorem row_bounds : ∀ k : Idx, Valid (rows k) k := by decide +kernel

theorem unit_indices : ∀ i : Label, ∃ k : Idx, Witness i.val i.val (pair k) := by
  decide +kernel

theorem contact_indices : ∀ p ∈ contacts, ∃ k : Idx, Witness p.1 p.2 (pair k) := by
  decide +kernel

theorem other_pairs : ∀ i j : Label, i < j → (i.val,j.val) ∉ contacts →
    constant (equation i.val j.val) < -(2*10^94) := by decide +kernel

theorem scalar_tests : Small (scalar 55) ∧
    7228469848683996668960689935151773 * 10^16 + 10^15 < (scalar 55).b ∧
    (scalar 55).b < 7228469848683996668960689935151774 * 10^16 - 10^15 := by
  decide +kernel

abbrev Bounded (a : Aff) := Small a ∧ |a.b| ≤ 10^50

theorem coordinate_tests : ∀ i : Label, Bounded (unpack (code i.val)).1 ∧
    Bounded (unpack (code i.val)).2.1 ∧ Bounded (unpack (code i.val)).2.2 := by
  decide +kernel

end Tammes23.Example
