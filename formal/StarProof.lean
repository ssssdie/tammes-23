import StarRules

/-! # Exact census of shift-free patterns in the chamber

The star test uses the signs of integer determinants of the 18-decimal
seed. The uniform perturbation estimate for using those signs at other
points is proved separately in the paper and in irreducible.py.
-/

namespace Tammes23.Stars

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def det (i j k : ℕ) : ℤ :=
  let (a,b,c) := centers.getD i (0,0,0)
  let (d,e,f) := centers.getD j (0,0,0)
  let (g,h,t) := centers.getD k (0,0,0)
  a*(e*t-f*h)+b*(f*g-d*t)+c*(d*h-e*g)

abbrev Link := ℕ × ℕ

/-- Neighbor and edge bit, for each incidence. -/
def links (i : ℕ) : List Link := graphEdges.zipIdx.filterMap fun ((a,b),j) =>
  if i == a then some (b,2^j) else if i == b then some (a,2^j) else none

def bits (l : List Link) : ℕ := l.foldr (fun e s => e.2 ||| s) 0

def pick : List Link → List (List Link)
  | [] => [[]]
  | a :: l =>
    let s := pick l
    s ++ s.map (List.cons a)

def surrounds (i : ℕ) (s : List Link) : Bool :=
  s.isEmpty || (decide (3 ≤ s.length) &&
    s.all fun j => s.any fun k => decide (0 < det i j.1 k.1))

def star (i : ℕ) : Rule :=
  let l := links i
  ⟨bits l, ((pick l).filter (surrounds i)).map fun s => bits l ^^^ bits s⟩

def order : List ℕ := [7,4,0,6,1,2,10,3,12,5,14,11,18,8,19,16,13,9,20,17,21,15]
def rules := order.map star

def edge (i j : ℕ) : ℕ := bits ((links i).filter fun a => a.1 == j)

def spokes (i : ℕ) : ℕ := bits (links i)

def plusMask := spokes 0 ||| edge 6 1 ||| edge 1 10 ||| edge 10 3 ||| edge 3 12
def minusMask := spokes 2 ||| edge 6 4 ||| edge 4 7 ||| edge 7 5 ||| edge 5 12

def allowed (x : ℕ) : Bool :=
  (x != 0) && (x != 2^43-1) && (((x &&& plusMask) == 0) == ((x &&& minusMask) == 0))

def patterns := (assemble rules).filter allowed

def witnessMasks := removals.map Prod.fst ++ finalMasks

theorem checked_data : centers.length = 22 ∧ graphEdges.length = 43 ∧
    (order.length = 22 ∧ ∀ i ∈ List.range 22, i ∈ order) ∧ used rules = 2^43-1 ∧
    plusMask &&& minusMask = 0 := by decide +kernel

theorem checked_signs : ∀ i ∈ order, surrounds i (links i) = true ∧
    ∀ j ∈ links i, ∀ k ∈ links i, j.1 ≠ k.1 →
      113 * 10^51 < (det i j.1 k.1).natAbs := by decide +kernel

theorem checked_rules : Valid rules := by
  unfold Valid
  decide +kernel

theorem exact_criterion (x : ℕ) : x ∈ patterns ↔
    x &&& (2^43-1) = x ∧ (∀ r ∈ rules, x &&& r.scope ∈ r.choices) ∧ allowed x = true := by
  rw [patterns,List.mem_filter,assembly_exact rules checked_rules]
  simp only [Fits,checked_data.2.2.2.1,and_assoc]

theorem compatible_count : (assemble rules).length = 1236 := by decide +kernel

theorem pattern_count : patterns.length = 1018 := by decide +kernel

end Tammes23.Stars
