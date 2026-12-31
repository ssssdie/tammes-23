import CutData

/-! # The exact constant and the three supporting planes

Discarding the tip at total slack 1/4000 leaves no point of the
unit sphere. The tip itself is a tetrahedron. Its apex is strictly
outside the sphere and its other three vertices are strictly inside.
-/

noncomputable section
namespace Tammes23.Chamber
open Finset
open Example (Label Site Axis turn dot_addL dot_addR dot_mulR dot_mulL)
set_option maxRecDepth 32000
set_option maxHeartbeats 180000000

def support (i : Axis) : Site := if i=0 then 5 else if i=1 then 16 else 9

def chamber (X : Site → V) (c : ℝ) : Set V := {y | sq3 y=1 ∧ ∀ i, inner3 (X i) y ≤ c}
def slack (X : Site → V) (c : ℝ) (y : V) (i : Axis) := c-inner3 (X (support i)) y
def total (X : Site → V) (c : ℝ) (y : V) := ∑ i, slack X c y i

theorem checked_cut : ∀ i, Checked boxRows i := by decide +kernel

theorem truncated {X : Site → V} {c : ℝ} (h : Located X) (hc : Sat threshold c)
    {y : V} (hy : y ∈ chamber X c) : total X c y < 1/4000 := by
  by_contra! ht
  apply dual_cover (cut_cover (rows_valid h hc) checked_cut) hy.1
  intro i
  simp only [planeRows]
  split_ifs
  · exact hy.2 _
  simp only [total,Fin.sum_univ_three,slack] at ht
  change c-inner3 (X 5) y+(c-inner3 (X 16) y)+(c-inner3 (X 9) y) ≥ _ at ht
  rw [dot_addL,dot_addL]
  linarith only [ht]

def levels (c : ℝ) (o : Option Axis) (j : Axis) :=
  if o=some j then c-1/4000 else c

def levelsB (o : Option Axis) (j : Axis) :=
  if o=some j then threshold-cut else threshold

def detB := bvol (base 5) (base 16) (base 9)
def tipB (o : Option Axis) := bnum (base 5) (base 16) (base 9)
  (levelsB o 0) (levelsB o 1) (levelsB o 2)
def detX (X : Site → V) := vol (X 5) (X 16) (X 9)
def tipN (X : Site → V) (c : ℝ) (o : Option Axis) := numerator (X 5) (X 16) (X 9)
  (levels c o 0) (levels c o 1) (levels c o 2)
def tip (X : Site → V) (c : ℝ) (o : Option Axis) := (detX X)⁻¹ • tipN X c o

abbrev Quiet (o : Option Axis) := ∀ i : Site, (∀ j, i ≠ support j) →
  hi (dp (base i) (tipB o)) < lo (threshold * detB)

theorem checked_tip :
    0 < lo detB ∧ hi (detB*detB) < lo (dp (tipB none) (tipB none)) ∧
    (∀ i, hi (dp (tipB (some i)) (tipB (some i))) < lo (detB*detB)) ∧
    Quiet none ∧ ∀ i, Quiet (some i) := by decide +kernel

structure Pyramid (X : Site → V) (c : ℝ) : Prop where
  unique : ∀ y z, (∀ i, inner3 (X (support i)) y = inner3 (X (support i)) z) → y=z
  levels_ok : ∀ o i, inner3 (X (support i)) (tip X c o) = levels c o i
  outer : 1 < sq3 (tip X c none)
  inner : ∀ i, sq3 (tip X c (some i)) < 1
  strict : ∀ o i, (∀ j, i ≠ support j) → inner3 (X i) (tip X c o) < c
  short : ∀ y ∈ chamber X c, total X c y < 1/4000

set_option maxHeartbeats 2700000

theorem pyramid {X : Site → V} {c : ℝ} (h : Located X) (hc : Sat threshold c) :
    Pyramid X c := by
  obtain ⟨pos,high,low,q,q'⟩ := checked_tip
  have hd : Sat detB (detX X) :=
    (located_sites h 5).dot ((located_sites h 16).cross (located_sites h 9))
  have hr := hd.pos pos
  have hv (o : Option Axis) (j : Axis) : Sat (levelsB o j) (levels c o j) := by
    unfold levelsB levels
    split_ifs
    · exact hc.sub cut_box
    · exact hc
  have n (o : Option Axis) : Enclosed (tipB o) (tipN X c o) :=
    ((Enclosed.smul (hv o 0) ((located_sites h 16).cross (located_sites h 9))).add
      (Enclosed.smul (hv o 1) ((located_sites h 9).cross (located_sites h 5)))).add
      (Enclosed.smul (hv o 2) ((located_sites h 5).cross (located_sites h 16)))
  refine ⟨?_,?_,?_,?_,?_,fun _ hy => truncated h hc hy⟩
  · intro y z he
    have ha : inner3 (X 5) y = inner3 (X 5) z := he 0
    have hb : inner3 (X 16) y = inner3 (X 16) z := he 1
    have hd' : inner3 (X 9) y = inner3 (X 9) z := he 2
    have eq := frame_identity (X 5) (X 16) (X 9) (y-z) (y-z)
    rw [Example.dot_subR (X 5),Example.dot_subR (X 16),Example.dot_subR (X 9),ha,hb,hd',
      sub_self,sub_self,sub_self,zero_mul,zero_mul,zero_mul,zero_add,zero_add] at eq
    exact sub_eq_zero.mp (Example.length_zero ((mul_eq_zero.mp eq).resolve_left hr.ne').le)
  · intro o i
    have eq := cramer (X 5) (X 16) (X 9) (levels c o 0) (levels c o 1) (levels c o 2)
    have val : inner3 (X (support i)) (tipN X c o) = detX X*levels c o i := by
      fin_cases i
      · exact eq.1
      · exact eq.2.1
      · exact eq.2.2
    rw [tip,dot_mulR,val,inv_mul_cancel_left₀ hr.ne']
  · have lt := (hd.mul hd).lt ((n none).dot (n none)) high
    simp only [sq3,tip,dot_mulL,dot_mulR]
    rw [lt_inv_mul_iff₀ hr,lt_inv_mul_iff₀ hr,mul_one]
    exact lt
  · intro i
    have lt := ((n (some i)).dot (n (some i))).lt (hd.mul hd) (low i)
    simp only [sq3,tip,dot_mulL,dot_mulR]
    rw [inv_mul_lt_iff₀ hr,inv_mul_lt_iff₀ hr,mul_one]
    exact lt
  · intro o i hi
    have qo : Quiet o := by cases o with | none => exact q | some j => exact q' j
    have lt := ((located_sites h i).dot (n o)).lt (hc.mul hd) (qo i hi)
    rw [tip,dot_mulR,inv_mul_lt_iff₀ hr,mul_comm (detX X)]
    exact lt

end Tammes23.Chamber
