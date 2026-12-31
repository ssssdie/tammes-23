import BoxRows

/-! # The sparse integer dual leaf

The certificate need not be an optimal dual solution. Each displayed
row has to be available at this state, with a large enough offset.
A strict scalar inequality is then sufficient to close the branch.
-/

noncomputable section
namespace Tammes23.Tree
open Grid Finset
open Example (Free Planar)
set_option maxHeartbeats 2000000

abbrev Coord := Free × Bool
def sparse (i : Free) (a : Pt) (j : Coord) : ℤ :=
  if j.1 = i then (if j.2 then a.2 else a.1) else 0
def vector (z : Free → P) (j : Coord) : ℝ := if j.2 then (z j.1).2 else (z j.1).1

structure Row where
  lhs : Coord → ℤ
  rhs : ℤ
  wt : ℤ

def Legal (A : State) (r : Row) : Prop :=
  (∃ i w a, Available A i w ∧ OneRow (A.box i) w a r.rhs ∧ r.lhs = sparse i a) ∨
  (∃ i j a d, i ≠ j ∧ TwoRow (A.box i) (A.box j) a d r.rhs ∧
    r.lhs = fun k => sparse i a k + sparse j d k)

def Dual (A : State) : Prop :=
  ∃ n : ℕ, ∃ row : Fin n → Row, (∀ i, 0 ≤ (row i).wt ∧ Legal A (row i)) ∧
    (∑ i, (row i).wt*(row i).rhs) < ∑ j, min 0 (∑ i, (row i).wt*(row i).lhs j)

theorem sparse_dot (i : Free) (a : Pt) (z : Free → P) :
    (∑ j, (sparse i a j:ℝ)*vector z j) = form (Mesh.raw a) (z i) := by
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · simp [sparse,vector,Mesh.raw,form,add_comm]
  · intro j _ hj
    simp [sparse,hj]
  · simp

theorem vector_unit {z : Free → P} (hz : ∀ i, cube (z i)) (j : Coord) :
    0 ≤ vector z j ∧ vector z j ≤ 1 := by
  obtain ⟨i,b⟩ := j
  cases b
  · exact ⟨(hz i).1,(hz i).2.1⟩
  · exact (hz i).2.2

variable {A : State} {p : Free → P}

theorem legal_valid (ok : Checked A) (hp : Planar p) (hs : Fits A p)
    {z : Free → P} (hz : ∀ i, cube (z i)) (he : ∀ i, chart (A.box i) (z i)=p i)
    {r : Row} (good : Legal A r) :
    (∑ j, ((r.lhs j):ℝ)*vector z j) ≤ (r.rhs:ℝ) := by
  rcases good with ⟨i,w,a,hw,h,hb⟩|⟨i,j,a,d,hij,h,hb⟩
  · rw [hb,sparse_dot]
    exact one_row_valid (hz i) (by rw [he]; exact available_valid ok hp hs hw) h
  · simp only [hb,Int.cast_add,add_mul,sum_add_distrib,sparse_dot]
    exact two_row_valid (hz i) (hz j) (by rw [he]; exact hs.1 _) (ok j)
      (by rw [he]; exact hp.1 _) (by rw [he,he];exact hp.2.1 _ _ hij) h

theorem dual_valid (ok : Checked A) (hp : Planar p) (hs : Fits A p)
    (close : Dual A) : False := by
  obtain ⟨n,r,good,strict⟩ := close
  choose z hz he using fun i => box_param (ok i) (hs.1 i)
  apply dual_exclusion (a:=fun i j => ((r i).lhs j:ℝ)) (b:=fun i => ((r i).rhs:ℝ))
    (w:=fun i => ((r i).wt:ℝ)) (fun i => by dsimp;exact_mod_cast (good i).1) _
    ⟨vector z,vector_unit hz,fun i => legal_valid ok hp hs hz he (good i).2⟩
  dsimp
  exact_mod_cast strict

end Tammes23.Tree
