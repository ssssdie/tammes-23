import Triangle

/-! # Five-step walks certify asymmetry of the exact contact graph

All 22 numbers of walks of length five with prescribed initial
vertex are different. We also check that adding a vertex of degree
at most two in the chamber gives exactly seven isomorphism types.
-/

namespace Tammes23.Chamber
open Finset
open Example (Site Axis contacts)
set_option maxRecDepth 32000
set_option maxHeartbeats 75000000

abbrev Slot := Option Site
abbrev Mask := Finset Axis

def adj (i j : Site) : Bool :=
  if i < j then decide ((i.val,j.val) ∈ contacts)
  else if j < i then decide ((j.val,i.val) ∈ contacts) else false
def links (s : Mask) (i : Site) := decide (∃ j ∈ s, i=support j)
def graph (s : Mask) : Slot → Slot → Bool
  | none, none => false
  | some i, none => links s i
  | none, some i => links s i
  | some i, some j => adj i j

def patterns : Finset Mask := {∅,{0},{1},{2},{0,1},{0,2},{1,2}}

theorem masks : patterns.card = 7 ∧ ∀ s : Mask, s ∈ patterns ↔ s ≠ univ := by
  decide +kernel

def count {α : Type} [Fintype α] (g : α → α → Bool) (w : α → ℕ) (i : α) :=
  ∑ j, if g i j then w j else 0

def w0 (_ : Site) := 1
def w1 (i : Site) : ℕ :=
  [5,5,5,5,5,4,4,4,4,4,4,4,4,4,4,3,3,3,3,3,3,3].getD i.val 0
def w2 (i : Site) : ℕ :=
  [21,20,22,19,21,16,20,17,14,14,18,15,19,14,17,12,12,11,13,13,11,9].getD i.val 0
def w3 (i : Site) : ℕ :=
  [93,89,96,85,90,70,84,70,54,51,72,61,78,52,68,46,46,41,49,47,38,34].getD i.val 0
def w4 (i : Site) : ℕ :=
  [392,366,408,342,376,290,368,299,199,190,311,242,344,193,286,191,182,158,209,191,146,125].getD i.val 0
def w5 (i : Site) : ℕ :=
  [1677,1564,1731,1463,1587,1244,1542,1240,783,720,1274,990,1432,738,1175,777,731,629,831,734,557,495].getD i.val 0

theorem walks : (∀ i, count adj w0 i = w1 i) ∧ (∀ i, count adj w1 i = w2 i) ∧
    (∀ i, count adj w2 i = w3 i) ∧ (∀ i, count adj w3 i = w4 i) ∧
    (∀ i, count adj w4 i = w5 i) ∧
    (∀ i j, w5 i = w5 j → i=j) ∧ (∀ i, 3 ≤ w1 i) := by decide +kernel

theorem support_order : ∀ i j, support i = support j → i=j := by decide +kernel

theorem free_degree : ∀ s ∈ patterns, count (graph s) (fun _ => 1) none < 3 := by
  decide +kernel

theorem is_free {s : Mask} (hs : s ∈ patterns) (i : Slot) :
    count (graph s) (fun _ => 1) i < 3 ↔ i=none := by
  cases i with
  | none => exact iff_of_true (free_degree s hs) rfl
  | some j =>
    have h := (walks.2.2.2.2.2.2 j).trans_eq (walks.1 j).symm
    have eq : count (graph s) (fun _ => 1) (some j) =
        (if links s j then 1 else 0) + count adj w0 j := by
      simp only [count,Fintype.sum_option,graph,w0]
    rw [eq]
    simp only [reduceCtorEq,iff_false]
    omega

theorem count_preserved {α : Type} [Fintype α] {a b : α → α → Bool}
    (e : Equiv.Perm α) (he : ∀ i j, a i j=b (e i) (e j)) {w : α → ℕ}
    (h : ∀ i, w i=w (e i)) (i : α) : count a w i=count b w (e i) := by
  apply Fintype.sum_equiv e
  intro j
  rw [he,h j]

theorem walk_preserved (e : Equiv.Perm Site) (he : ∀ i j, adj i j=adj (e i) (e j))
    {w v : Site → ℕ} (hv : ∀ i, count adj w i = v i) (h : ∀ i, w i=w (e i)) :
    ∀ i, v i=v (e i) := fun i => (hv i).symm.trans ((count_preserved e he h i).trans (hv (e i)))

theorem rigid (e : Equiv.Perm Site) (he : ∀ i j, adj i j=adj (e i) (e j)) (i : Site) :
    e i=i := by
  obtain ⟨a,b,c,d,f,distinct,_⟩ := walks
  have k := walk_preserved e he f (walk_preserved e he d (walk_preserved e he c
    (walk_preserved e he b (walk_preserved e he a (fun _ => rfl)))))
  exact distinct _ _ (k i).symm

end Tammes23.Chamber
