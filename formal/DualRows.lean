import DualBound
import ExampleProof

/-! # A concrete approximate inverse on the 22-point slice

Row none is the positive scalar bound; row (some k) reconstructs the
negative of coordinate k. The sparse edge sums equal the full sums by
the checked incidence test. All tests here are integer comparisons.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000

def contact (e : Edge) := edgeList.getD e.val (0,0)
def inc (i : Site) := (incidents.getD i.val []).toFinset
def which : Option Col → ℕ
  | none => 0
  | some (i,r) => 1+3*i.val+r.val
def mult (k : Option Col) (i : ℕ) : ℤ := (dualRows.getD (which k) []).getD i 0

def axis {R : Type} (x : R × R × R) (a : Axis) : R :=
  if a=0 then x.1 else if a=1 then x.2.1 else x.2.2
def centerI (j : Col) : ℤ := (axis (unpack (code j.1.val)) j.2).b
def edgeCoeff {R : Type} [Zero R] [Add R] (x : Col → R) (e : Edge) (j : Col) :=
  (if j.1=(contact e).1 then x ((contact e).2,j.2) else 0) +
  (if j.1=(contact e).2 then x ((contact e).1,j.2) else 0)

def moment {R : Type} [CommRing R] (p : ℕ → R) (x : Col → R) (j : Col) :=
  axis (p 66*x (j.1,2)-p 67*x (j.1,1),
        p 67*x (j.1,0)-p 65*x (j.1,2),
        p 65*x (j.1,1)-p 66*x (j.1,0)) j.2

def force {R : Type} [CommRing R] (p : ℕ → R) (x : Col → R) (j : Col) :=
  (∑ e ∈ inc j.1, p e.val * edgeCoeff x e j) +
    p (43+j.1.val)*x j + moment p x j

abbrev ResidualOK (k : Option Col) (j : Col) :=
  |force (mult k) centerI j + (if k=some j then 10^70 else 0)| ≤ 10^56

theorem contact_test : ∀ e : Edge, (contact e).1 < (contact e).2 ∧
    ((contact e).1.val,(contact e).2.val) ∈ contacts := by decide +kernel

theorem incidence_test : ∀ i : Site, ∀ e : Edge,
    i=(contact e).1 ∨ i=(contact e).2 → e ∈ inc i := by decide +kernel

theorem mult_sizes : ∀ k : Option Col, ∀ i : Fin 68, |mult k i.val| ≤ 10^25 := by
  decide +kernel

theorem beta_sum : (∑ e : Edge, mult none e.val) = 900699*10^18 := by decide +kernel

theorem reconstruct_sum : ∀ j : Col, (∑ e : Edge, mult (some j) e.val) = 0 := by
  decide +kernel

theorem column_balls : ∀ e : Edge, 0 ≤ mult none e.val ∧
    (∑ j : Col, mult (some j) e.val ^ 2) ≤ mult none e.val ^ 2 := by
  decide +kernel

theorem beta_equilibrium : ∀ j : Col, ResidualOK none j := by decide +kernel

end Tammes23.Example
