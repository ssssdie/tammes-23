import Farkas

/-! # A finite injection on integer targets gives a geometric match

For the second handedness it is the whole packing that is reflected,
not individual representatives. Target order is fixed by the data.
-/

noncomputable section
namespace Tammes23.Tree
open Grid
open Example (Free Planar Label Site Packing Anchors Order23 freeIndex ChartData targetFrames
  Hit eastPt east labelAt Frame frames act Matched chosen orient)
set_option maxHeartbeats 2000000

def embed (i : Site) : Label := ⟨i.val,by omega⟩
def handed (r : Bool) (q : Pt) : Pt := if r then (q.1,-q.2) else q
def turned (r : Bool) (x : P) : P := if r then (x.1,-x.2) else x
def bottom (r : Bool) (C : Cell) : Pt := if r then (C.lo.1,-C.hi.2) else C.lo
def top (r : Bool) (C : Cell) : Pt := if r then (C.hi.1,-C.lo.2) else C.hi
def mirror (r : Bool) (i : Example.Axis) : V :=
  if r && i==1 then (0,-1,0) else Example.standard i

def Close (C : Cell) (r : Bool) (q : Pt) := ∀ b, dist2 (handed r q) (rect C b) ≤ 3600^2
def Assign (A : State) (r : Bool) (j : Label) : Option Pt → Prop
  | none => j=0
  | some q => (q=eastPt ∧ j=1) ∨ ∃ i, j=freeIndex i ∧ Close (A.box i) r q

def LocalLeaf (A : State) : Prop :=
  ∃ f ∈ targetFrames, ∃ π : Order23, ∃ r : Bool, ∀ i, Assign A r (π (embed i)) (labelAt f i)

theorem mirror_mem (r : Bool) : mirror r ∈ frames := by
  intro i j
  cases r <;> fin_cases i <;> fin_cases j <;> norm_num [mirror,Example.standard,inner3]

theorem mirror_action (r : Bool) (v : V) : act (mirror r) v =
    if r then (v.1,-v.2.1,v.2.2) else v := by
  cases r <;> norm_num [act,mirror,Example.standard,Prod.smul_mk,Prod.mk_add_mk,
    show (2:Example.Axis) ≠ 0 by decide,show (2:Example.Axis) ≠ 1 by decide]

theorem mirror_chart (r : Bool) (x : P) : act (mirror r) (stereo x) = stereo (turned r x) := by
  rw [mirror_action]
  cases r <;> simp [turned,stereo,ell,rad,neg_div]

theorem mirror_box {C : Cell} {x : P} (r : Bool) (h : InBox (pt C.lo) (pt C.hi) x) :
    InBox (pt (bottom r C)) (pt (top r C)) (turned r x) := by
  obtain ⟨a,b,c,d⟩ := h
  cases r
  · exact ⟨a,b,c,d⟩
  · simp only [InBox,pt,liftPt,bottom,top,turned,if_true,Int.cast_neg,neg_div,neg_le_neg_iff]
    exact ⟨a,b,d,c⟩

theorem mirror_distance (q v : Pt) : dist2 (handed true q) v = dist2 q (v.1,-v.2) := by
  simp only [dist2,handed,if_true];ring

theorem close_valid {C : Cell} {r : Bool} {q : Pt} (h : Close C r q) :
    dist2 q (bottom r C) ≤ 3600^2 ∧
    dist2 q ((bottom r C).1,(top r C).2) ≤ 3600^2 ∧
    dist2 q ((top r C).1,(bottom r C).2) ≤ 3600^2 ∧
    dist2 q (top r C) ≤ 3600^2 := by
  cases r
  · exact ⟨h (false,false),h (false,true),h (true,false),h (true,true)⟩
  · have hh (b : Corner) := (mirror_distance _ _).symm.trans_le (h b)
    exact ⟨hh (false,true),hh (false,false),hh (true,true),hh (true,false)⟩

variable {A : State} {p : Free → P} {y : Packing}

theorem assign_valid (ok : Checked A) (hs : Fits A p) (a : Anchors y)
    (he : ∀ i, y (freeIndex i) = stereo (p i))
    {r : Bool} {j : Label} {q : Option Pt} (h : Assign A r j q) :
    Hit q (act (mirror r) (y j)) := by
  cases q with
  | none =>
    change j = 0 at h
    rw [h,a.1,mirror_action]
    cases r <;> simp [Hit]
  | some q =>
    rcases h with ⟨rfl,rfl⟩|⟨i,rfl,hh⟩
    · rw [a.2,mirror_action]
      exact Or.inl ⟨rfl,by cases r <;> simp [east]⟩
    · rw [he,mirror_chart]
      exact Or.inr ⟨_,_,_,rfl,mirror_box r (inside_box (ok _) (hs.1 i)),close_valid hh⟩

theorem local_valid (ok : Checked A) (hs : Fits A p) (a : Anchors y)
    (he : ∀ i, y (freeIndex i) = stereo (p i)) (leaf : LocalLeaf A) : ∃ π, Matched y π := by
  obtain ⟨f,hf,π,r,hh⟩ := leaf
  exact ⟨π,f,hf,mirror r,mirror_mem r,fun i => assign_valid ok hs a he (hh i)⟩

end Tammes23.Tree
