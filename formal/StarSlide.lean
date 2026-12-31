import StarOrder

/-! # A check of every deletion on the 1018 masks

The relation is inclusion of edge masks. At each step the designated witness
is still present, is comparable with the deleted element, and dominates
its strict lower set or is dominated by its strict upper set. Thus every
chain through the element can be extended by the witness. -/

namespace Tammes23.Stars
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000

def sub (x y : ℕ) : Bool := (x &&& y) == x

def isSlide (x w : ℕ) (rest : List ℕ) : Bool :=
  rest.contains w && (x != w) &&
    ((sub w x && rest.all (fun z => !sub z x || sub z w)) ||
     (sub x w && rest.all (fun z => !sub x z || sub w z)))

def masks (l : List (ℕ × ℕ)) (s : List ℕ) := l.map Prod.fst ++ s

def slides : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (x,w) :: l, s => isSlide x w (masks l s) && slides l s

theorem check_slide {x w : ℕ} {l t : List (ℕ × ℕ)} {s : List ℕ}
    (h : slides (l ++ (x,w) :: t) s = true) :
    w ∈ masks t s ∧ x ≠ w ∧
    ((w &&& x = w ∧ ∀ z ∈ masks t s, z &&& x = z → z &&& w = z) ∨
     (x &&& w = x ∧ ∀ z ∈ masks t s, x &&& z = x → w &&& z = w)) := by
  induction l with
  | nil =>
    have ht := (Bool.and_eq_true _ _).mp h |>.1
    simpa [isSlide, sub, and_assoc, ← imp_iff_not_or] using ht
  | cons a l ih =>
    cases a
    exact ih ((Bool.and_eq_true _ _).mp h).2

theorem slide_lengths : removals.length = 920 ∧ finalMasks.length = 98 := by decide +kernel

theorem slides_append (l t : List (ℕ × ℕ)) (s : List ℕ) :
    slides (l ++ t) s = (slides l (masks t s) && slides t s) := by
  induction l with
  | nil => simp [slides]
  | cons a l ih =>
    cases a
    rw [List.cons_append,slides,slides,ih]
    simp only [masks,List.map_append,List.append_assoc,Bool.and_assoc]

theorem slides_block (n : ℕ) {l : List (ℕ × ℕ)} {s : List ℕ}
    (h : slides (l.take n) (masks (l.drop n) s) = true)
    (k : slides (l.drop n) s = true) : slides l s = true := by
  have e := slides_append (l.take n) (l.drop n) s
  rw [List.take_append_drop,h,k] at e
  exact e

/-- Bound peak memory by checking twenty consecutive blocks separately.
The suffix for each block still contains all later masks. -/
theorem slides_valid : slides removals finalMasks = true := by
  iterate 20
    refine slides_block 46 ?_ ?_
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem every_slide (l t : List (ℕ × ℕ)) (x w : ℕ)
    (h : removals = l ++ (x,w) :: t) :
    w ∈ masks t finalMasks ∧ x ≠ w ∧
    ((w &&& x = w ∧ ∀ z ∈ masks t finalMasks, z &&& x = z → z &&& w = z) ∨
     (x &&& w = x ∧ ∀ z ∈ masks t finalMasks, x &&& z = x → w &&& z = w)) :=
  check_slide (l:=l) (h ▸ slides_valid)

end Tammes23.Stars
