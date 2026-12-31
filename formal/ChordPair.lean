import Nearest

/-! # A quadratic lower bound for the cost along a fixed labeling

The frame contribution vanishes to first order by stationarity.
The contribution from the last slot is controlled even at a corner.
-/

noncomputable section
namespace Tammes23.Chamber
open Finset
open Example (Packing Label Site Frame frames act first22 OptimalCore Realization configs
  isometry cap dot_subL dot_subR dot_addR swap_pair turn)
set_option maxHeartbeats 3500000
set_option maxRecDepth 6900

variable {c d : ℝ} {X : Site → V} {x v : V} {R Q : Frame}
  {f : Slot ≃ Label} {y : Packing}

theorem err2_nonneg (u w : Packing) : 0 ≤ err2 u w :=
  sum_nonneg fun _ _ => chord_nonneg _ _

theorem zero_err2 {u w : Packing} (h : err2 u w ≤ 0) : u=w := by
  funext i
  have hh := (err2_single u w i).trans h
  unfold chord at hh
  have h1 := sq_nonneg ((u i).1-(w i).1)
  have h2 := sq_nonneg ((u i).2.1-(w i).2.1)
  have h3 := sq_nonneg ((u i).2.2-(w i).2.2)
  ext <;> nlinarith only [hh,h1,h2,h3]

theorem slot_bound (u w : Packing) (i : Label) (hd : 0≤d) (h : err2 u w ≤ d^2) :
    len (u i-w i) ≤ d := by
  rw [len_bound hd,sq3_diff]
  exact (err2_single u w i).trans h

theorem shift_from_slots (hd : 0≤d)
    (h : err2 (placed X x f R) (placed X v f Q) ≤ d^2) :
    ShiftBound X R Q d ∧ len (act Q v-act R x) ≤ d := by
  have le (i : Slot) := slot_bound _ _ (f i) hd h
  simp only [place_at] at le
  constructor
  · intro i
    unfold change
    rw [len_flip]
    exact le (some i)
  rw [len_flip]
  exact le none

theorem last_displacement (hx : Located X) (core : Core X c)
    (h : x ∈ chamber X c) (hq : Q ∈ frames) (hd : 0≤d)
    (hs : ShiftBound X R Q d) (hl : len (act Q v-act R x) ≤ d) :
    len (v-x) ≤ 6*d := by
  have hh := change_le hx core.unit hd hs x
  rw [len_unit h.1,mul_one] at hh
  rw [← len_rot hq,act_sub]
  have ht := len_chain (act Q v) (act R x) (act Q x)
  rw [len_flip (act R x)] at ht
  unfold change at hh
  linarith only [ht,hh,hl]

theorem last_contribution (hx : Located X) (hc : Sat threshold c)
    (core : Core X c) (hc0 : 0≤c) (hu : c≤levelWide)
    (h : x ∈ chamber X c) (k : v ∈ chamber X c)
    (hr : R ∈ frames) (hq : Q ∈ frames)
    (opt : Nearest c y (placed X x f R))
    (small : len (localY y f R none-x) ≤ 4/10^6)
    (hd : 0≤d) (hs : ShiftBound X R Q d) (hl : len (act Q v-act R x) ≤ d) :
    2*inner3 (act R (localY y f R none-x)) (act Q (v-x)) ≤ d^2/10 := by
  let a := localY y f R none-x
  have le := last_displacement hx core h hq hd hs hl
  have step := change_le hx core.unit hd hs (v-x)
  have move := step.trans (mul_le_mul_of_nonneg_left le (by linarith only [hd]))
  have sh : len (act R a) ≤ 4/10^6 := by rw [len_rot hr];exact small
  have bound := (dot3_le (act R a) (change R Q (v-x))).trans
    (mul_le_mul sh move (len_nonneg _) (by norm_num))
  have norm : inner3 a (v-x) ≤ 1/1000*chord x v :=
    cap_normal hx hc hc0 core.lt.le hu h k small (local_best _ core hr opt)
  rw [change,dot_subR,isometry hr] at bound
  rw [len_bound (by linarith only [hd] : 0≤6*d),sq3_diff,chord_flip] at le
  change 2*inner3 (act R a) _ ≤ _
  linarith only [le,bound,norm,sq_nonneg d]

def pairing (y w u : Packing) := ∑ j, 2*inner3 (y j-w j) (u j-w j)

theorem cost_gap (y w u : Packing) : err2 y u=err2 y w+err2 w u-pairing y w u := by
  unfold err2 pairing
  rw [← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => square_compare _ _ _

def frameTerm (y : Packing) (X : Site → V) (x : V) (f : Slot ≃ Label) (R Q : Frame)
    (i : Slot) :=
  2*inner3 (act R (localY y f R i-picture X x i)) (change R Q (picture X x i))

theorem pair_parts (y : Packing) (X : Site → V) (x v : V) (f : Slot ≃ Label)
    (hr : R ∈ frames) (Q : Frame) :
    pairing y (placed X x f R) (placed X v f Q) =
    (∑ i, frameTerm y X x f R Q i) +
      2*inner3 (act R (localY y f R none-x)) (act Q (v-x)) := by
  unfold pairing
  rw [← f.sum_comp (fun j => 2*inner3 (y j-placed X x f R j) (placed X v f Q j-placed X x f R j)),
    Fintype.sum_option,Fintype.sum_option]
  simp only [place_at,frameTerm,picture,act_sub,localY,redo hr,change,dot_subR]
  ring

theorem local_small (hr : R ∈ frames) (short : err2 y (placed X x f R) ≤ (4/10^6)^2)
    (i : Slot) : len (localY y f R i-picture X x i) ≤ 4/10^6 := by
  have h := slot_bound _ _ (f i) (by norm_num) short
  rw [place_at] at h
  rw [← len_rot hr,act_sub,localY,redo hr]
  exact h

theorem frame_contribution (hx : Located X) (core : Core X c) (h : x ∈ chamber X c)
    (hr : R ∈ frames) (hq : Q ∈ frames)
    (opt : Nearest c y (placed X x f R))
    (short : err2 y (placed X x f R) ≤ (4/10^6)^2)
    (hd : 0≤d) (hs : ShiftBound X R Q d) :
    ∑ i, frameTerm y X x f R Q i ≤ 23*(d^2/10000) := by
  have hu (i : Slot) : sq3 (picture X x i)=1 := by
    cases i with
    | none => exact h.1
    | some j => exact core.unit j
  have hh := sum_le_sum (s:=univ) fun i _ =>
    change_small hx core.unit hd hs hr hq (hu i) (local_small hr short i)
  rw [sum_add_distrib,stationary _ core h hr opt,zero_add,sum_const,card_univ,nsmul_eq_mul] at hh
  have hc : Fintype.card Slot=23 := by simp [Slot,Example.Site]
  rw [hc,Nat.cast_ofNat] at hh
  exact hh

theorem separation_estimate (hx : Located X) (hc : Sat threshold c)
    (core : Core X c) (hc0 : 0≤c) (hu : c≤levelWide)
    (h : x ∈ chamber X c) (k : v ∈ chamber X c)
    (hr : R ∈ frames) (hq : Q ∈ frames)
    (opt : Nearest c y (placed X x f R))
    (short : err2 y (placed X x f R) ≤ (4/10^6)^2) :
    err2 y (placed X x f R) + err2 (placed X x f R) (placed X v f Q)/2 ≤
      err2 y (placed X v f Q) := by
  let u := placed X x f R
  let w := placed X v f Q
  let δ := Real.sqrt (err2 u w)
  have hd : 0≤δ := Real.sqrt_nonneg _
  have eq : δ^2=err2 u w := Real.sq_sqrt (err2_nonneg _ _)
  obtain ⟨hs,hl⟩ := shift_from_slots hd eq.symm.le
  have l := last_contribution hx hc core hc0 hu h k hr hq opt (local_small hr short none) hd hs hl
  have b := frame_contribution hx core h hr hq opt short hd hs
  rw [cost_gap y (placed X x f R) (placed X v f Q),pair_parts _ _ _ _ _ hr]
  change err2 y u+err2 u w/2 ≤ err2 y u+err2 u w-_
  linarith only [eq,l,b,sq_nonneg δ]

end Tammes23.Chamber
