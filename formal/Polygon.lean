import Forest
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # From the cyclic vertex arrays of the replay to checked cells

The only polygon hypotheses are integer comparisons made in the replay:
containment in the stored box and strictly positive consecutive turns.
There is no hypothesis about how a hull was computed. An ordered segment
and a singleton have four rows, allowing edges of length zero.
-/

noncomputable section
namespace Tammes23.Tree
open Grid Finset
set_option maxHeartbeats 2000000

def line (a b : Pt) : Wall :=
  ⟨(a.2-b.2, b.1-a.1), a.1*b.2-a.2*b.1⟩

def turn (a b c : Pt) : ℤ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem line_test (a b c : Pt) : test (line a b) c = turn a b c := by
  simp only [line,test,zz,turn]; ring

theorem line_turn (a b c : Pt) : wedge (line a b).a (line b c).a = turn a b c := by
  simp only [line,wedge,turn]; ring

def chain {n : ℕ} (v : Fin n → Pt) (w : Fin n → Wall) (l u : Pt) : Cell :=
  ⟨n,w,v,fun i => v (finRotate n i),l,u⟩

theorem chain_valid {n : ℕ} (v : Fin n → Pt) (w : Fin n → Wall) (l u : Pt)
    (hn : 0 < n) (hbox : ∀ i, Mesh.Inside l u (v i))
    (hbal : (∑ i, (w i).a.1)=0 ∧ (∑ i, (w i).a.2)=0)
    (hends : ∀ i, test (w i) (v i) = 0 ∧ test (w i) (v (finRotate n i)) = 0)
    (hturn : ∀ i, 0 < wedge (w i).a (w (finRotate n i)).a) :
    Valid (chain v w l u) := by
  refine ⟨hn,hbal,hends,?_,?_,?_⟩
  · intro i
    let j := (finRotate n).symm i
    have eq : finRotate n j = i := (finRotate n).apply_symm_apply _
    exact ⟨j,eq ▸ (hends j).2,by simpa only [chain,eq] using hturn j⟩
  · intro i
    refine ⟨finRotate n i,(hends _).1,?_⟩
    have h := hturn i
    simp only [chain,wedge] at h ⊢
    linarith
  · rintro x ⟨i,rfl|rfl⟩ <;> exact hbox _

def edges {n : ℕ} (v : Fin n → Pt) (i : Fin n) := line (v i) (v (finRotate n i))

theorem loop_valid {n : ℕ} (v : Fin n → Pt) (l u : Pt) (hn : 3 ≤ n)
    (hbox : ∀ i, Mesh.Inside l u (v i))
    (hturn : ∀ i, 0 < turn (v i) (v (finRotate n i)) (v (finRotate n (finRotate n i)))) :
    Valid (chain v (edges v) l u) := by
  refine chain_valid _ _ _ _ (by omega) hbox ?_ ?_ ?_
  · have hx := Equiv.sum_comp (finRotate n) (fun i => (v i).1)
    have hy := Equiv.sum_comp (finRotate n) (fun i => (v i).2)
    simp only [edges,line,sum_sub_distrib,hx,hy,sub_self,and_self]
  · intro i
    simp only [edges,line_test,turn]; constructor <;> ring
  · intro i
    simpa only [edges,line_turn] using hturn i

def atPt (a x : Pt) : Wall := ⟨a,-zz a x⟩
def axisPos (k : Bool) : Pt := if k then (0,1) else (1,0)
def axisNeg (k : Bool) : Pt := if k then (0,-1) else (-1,0)
def axisVal (k : Bool) (v : Pt) : ℤ := if k then v.2 else v.1
def lowerEnd (a b : Pt) : Pt := (min a.1 b.1,min a.2 b.2)
def upperEnd (a b : Pt) : Pt := (max a.1 b.1,max a.2 b.2)

def singleCell (a : Pt) : Cell :=
  chain (n:=4) (fun _ => a)
    ![atPt (1,0) a, atPt (0,1) a, atPt (-1,0) a, atPt (0,-1) a] a a

def segCell (a b : Pt) (k : Bool) : Cell :=
  chain (n:=4) ![a,b,b,a]
    ![line a b, atPt (axisNeg k) b, line b a, atPt (axisPos k) a]
    (lowerEnd a b) (upperEnd a b)

theorem cycle4 (i : Fin 4) : finRotate 4 i = ![(1:Fin 4),2,3,0] i := by
  fin_cases i <;> rfl

theorem single_valid (a : Pt) : Valid (singleCell a) := by
  refine chain_valid _ _ _ _ (by decide) (by simp [Mesh.Inside]) ?_ ?_ ?_
  · norm_num [Fin.sum_univ_succ,atPt]
  · intro i; fin_cases i <;> simp [test,atPt]
  · intro i; rw [cycle4]; fin_cases i <;> change (0:ℤ) < 1 <;> decide

theorem seg_valid (a b : Pt) (k : Bool) (h : axisVal k a < axisVal k b) :
    Valid (segCell a b k) := by
  refine chain_valid _ _ _ _ (by decide) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;>
      simp [Mesh.Inside,lowerEnd,upperEnd]
  · cases k <;> norm_num [Fin.sum_univ_succ,atPt,axisPos,axisNeg,line]
  · intro i; rw [cycle4]
    fin_cases i <;> constructor <;> simp [test,atPt,line,zz] <;> ring
  · intro i; rw [cycle4]
    cases k <;> fin_cases i <;> simp [wedge,line,atPt,axisPos,axisNeg,axisVal] at h ⊢ <;>
      linarith

theorem orient_segment (a b : Pt) (h : a ≠ b) :
    ∃ k, axisVal k a < axisVal k b ∨ axisVal k b < axisVal k a := by
  by_cases h1 : a.1 = b.1
  · exact ⟨true,lt_or_gt_of_ne (show a.2 ≠ b.2 from fun he => h (Prod.ext h1 he))⟩
  · exact ⟨false,lt_or_gt_of_ne h1⟩

/-- The three possible representations at a replay state. For a segment
    put the lesser endpoint first in any coordinate of positive span. -/
inductive Shape where
  | spot (a : Pt)
  | stick (a b : Pt) (k : Bool)
  | loop {n : ℕ} (v : Fin n → Pt) (l u : Pt)

def shapeCell : Shape → Cell
  | .spot a => singleCell a
  | .stick a b k => segCell a b k
  | .loop v l u => chain v (edges v) l u

def turnsOK : Shape → Prop
  | .spot _ => True
  | .stick a b k => axisVal k a < axisVal k b
  | .loop (n:=n) v l u =>
    3 ≤ n ∧ (∀ i, Mesh.Inside l u (v i)) ∧
    ∀ i, 0 < turn (v i) (v (finRotate n i)) (v (finRotate n (finRotate n i)))

theorem shape_valid (s : Shape) (h : turnsOK s) : Valid (shapeCell s) := by
  cases s with
  | spot a => exact single_valid a
  | stick a b k => exact seg_valid a b k h
  | loop v l u => exact loop_valid v l u h.1 h.2.1 h.2.2

end Tammes23.Tree
