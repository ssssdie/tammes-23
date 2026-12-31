import Interpolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# An algebraic covering test for a finite mesh

The ray is allowed to pass through vertices. An upward crossing has
its starting endpoint on or below the ray's line and its last endpoint
strictly above it. We only use the signs of determinants.
-/

noncomputable section
namespace Tammes23.Mesh

def diff (a b : P) : P := (a.1-b.1,a.2-b.2)
def det (a b : P) : ℝ := a.1*b.2-a.2*b.1
def area (a b c : P) : ℝ := det a b + det b c + det c a
def face (p a b : P) : ℝ := det (diff a p) (diff b p)

theorem translated (p a b c : P) :
    area (diff a p) (diff b p) (diff c p) = area a b c := by
  simp only [area,det,diff]; ring

theorem det_neg (a b : P) : det b a = -det a b := by unfold det; ring

def up (d a b : P) : ℤ := if det d a ≤ 0 ∧ 0 < det d b ∧ 0 < det a b then 1 else 0
def flux (d a b : P) := up d a b - up d b a
def flag (d a : P) : ℤ := if 0 < det d a then 1 else 0
def loop3 (d a b c : P) := flux d a b + flux d b c + flux d c a

theorem reverse_flux (d a b : P) : flux d b a = -flux d a b := by unfold flux; ring

theorem exterior_flux {d a b : P} (h : 0 < det a b) : 0 ≤ flux d a b := by
  have h' : ¬0 < det b a := by rw [det_neg]; linarith
  simp only [flux,up,h',and_false,ite_false,sub_zero]
  split <;> norm_num

theorem unit_flux {a b : P} (h : 0 < det a b) : flux a a b = 1 := by
  have hz : det a a = 0 := by unfold det; ring
  simp [flux,up,h,hz]

theorem up_flux {d a b l : P} (ha : 0 < det l a) (hb : 0 < det l b)
    (h1 : det d a ≤ 0) (h2 : 0 < det d b) :
    flux d a b = if 0 < det l d then 1 else 0 := by
  have id : det l d * det a b = det l a * det d b - det l b * det d a := by
    unfold det; ring
  have sign : 0 < det l d * det a b := by
    rw [id]
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hb.le h1) (mul_pos ha h2))
  have he : 0 < det a b ↔ 0 < det l d := by
    rcases mul_pos_iff.mp sign with h | h <;> constructor <;> intro <;> linarith
  simp [flux,up,h1,h2,he,not_le.mpr h2]

theorem telescoping {d a b l : P} (ha : 0 < det l a) (hb : 0 < det l b) :
    flux d a b = if 0 < det l d then flag d b - flag d a else 0 := by
  rcases le_or_gt (det d a) 0 with ha' | ha' <;> rcases le_or_gt (det d b) 0 with hb' | hb'
  · simp [flux,up,flag,not_lt.mpr ha',not_lt.mpr hb']
  · rw [up_flux ha hb ha' hb']
    simp [flag,not_lt.mpr ha',hb']
  · rw [reverse_flux, up_flux hb ha hb' ha']
    simp [flag,not_lt.mpr hb',ha']
    split <;> simp
  · simp [flux,up,flag,not_le.mpr ha',not_le.mpr hb',ha',hb']

theorem loop_zero {d a b c : P} (h : 0 < area a b c) (hab : det a b < 0) :
    loop3 d a b c = 0 := by
  let l := diff b a
  have ha : 0 < det l a := by
    simp only [l,diff,det] at *; linarith
  have hb : 0 < det l b := by
    simp only [l,diff,det] at *; linarith
  have hc : 0 < det l c := by
    simp only [l,diff,area,det] at *; linarith
  unfold loop3
  rw [telescoping ha hb, telescoping hb hc, telescoping hc ha]
  split <;> ring

theorem triangle_signs {d a b c : P} (h : 0 < area a b c) (hloop : loop3 d a b c ≠ 0) :
    0 ≤ det a b ∧ 0 ≤ det b c ∧ 0 ≤ det c a := by
  refine ⟨not_lt.mp (fun hh => hloop (loop_zero h hh)), ?_, ?_⟩
  · by_contra! hn
    have hr : 0 < area b c a := by unfold area at *; linarith
    have bad := loop_zero (d:=d) hr hn
    apply hloop
    unfold loop3 at *; linarith
  · by_contra! hn
    have hr : 0 < area c a b := by unfold area at *; linarith
    have bad := loop_zero (d:=d) hr hn
    apply hloop
    unfold loop3 at *; linarith

def triple {α : Type*} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

theorem barycentric {p a b c : P} (h : 0 < area a b c)
    (sgn : 0 ≤ face p a b ∧ 0 ≤ face p b c ∧ 0 ≤ face p c a) :
    ∃ w : Fin 3 → ℝ, Mean w (triple a b c) p := by
  refine ⟨triple (face p b c/area a b c) (face p c a/area a b c)
    (face p a b/area a b c), ?_⟩
  constructor
  · intro i
    obtain ⟨ha,hb,hc⟩ := sgn
    fin_cases i <;> simp [triple] <;> exact div_nonneg (by assumption) h.le
  all_goals
    simp [Fin.sum_univ_succ, triple]
    field_simp
    simp only [face,area,det,diff]
    ring

theorem triangle_mean {p d a b c : P} (ha : 0 < area a b c)
    (h : loop3 d (diff a p) (diff b p) (diff c p) ≠ 0) :
    ∃ w : Fin 3 → ℝ, Mean w (triple a b c) p := by
  apply barycentric ha
  exact triangle_signs (by rwa [translated]) h

end Tammes23.Mesh
