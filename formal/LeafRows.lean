import Crossings

/-! # What a dual or matching leaf needs to check

Offsets are recomputed at four or sixteen corners, for arbitrary
integer slopes. Matching needs an injection on the core slots only;
the remaining slot of the permutation is then forced.
-/

noncomputable section
namespace Tammes23.Tree
open Grid Finset
open Example (Free Label Site Order23 targetFrames labelAt)
set_option maxHeartbeats 2200000

def fourMax (f : Corner → ℤ) :=
  max (max (f (false,false)) (f (true,false))) (max (f (false,true)) (f (true,true)))

theorem fourMax_le (f : Corner → ℤ) (v : Corner) : f v ≤ fourMax f := by
  rcases v with ⟨a,b⟩
  cases a <;> cases b <;> simp [fourMax]

def offset1 (C : Cell) (w : Wall) (a : Pt) :=
  fourMax fun v => sky a v - test w (rect C v) / 4096

def offset2 (C D : Cell) (a d : Pt) :=
  fourMax fun v => fourMax fun u =>
    sky a v + sky d u - integerPair false D (rect C v) (rect D u) / 4096

theorem offset1_ok (C : Cell) (w : Wall) (a : Pt) : OneRow C w a (offset1 C w a) :=
  fun v => fourMax_le (fun u => sky a u - test w (rect C u) / 4096) v

theorem offset2_ok (C D : Cell) (a d : Pt) : TwoRow C D a d (offset2 C D a d) := by
  intro v u
  let f := fun x y => sky a x + sky d y - integerPair false D (rect C x) (rect D y) / 4096
  exact (fourMax_le (f v) u).trans (fourMax_le (fun x => fourMax (f x)) v)

inductive RuleRow where
  | one (i : Free) (w : Wall) (a : Pt)
  | two (i j : Free) (a d : Pt)

def enabled (A : State) : RuleRow → Prop
  | .one i w _ => Available A i w
  | .two i j _ _ => i ≠ j

def rowCost (A : State) : RuleRow → ℤ
  | .one i w a => offset1 (A.box i) w a
  | .two i j a d => offset2 (A.box i) (A.box j) a d

def rowCoeff : RuleRow → Coord → ℤ
  | .one i _ a => sparse i a
  | .two i j a d => fun k => sparse i a k + sparse j d k

theorem coefficients_legal {A : State} {r : RuleRow} (n : ℕ) (h : enabled A r) :
    Legal A ⟨rowCoeff r,rowCost A r,n⟩ := by
  cases r with
  | one i w a => exact Or.inl ⟨i,w,a,h,offset1_ok _ _ _,rfl⟩
  | two i j a d => exact Or.inr ⟨i,j,a,d,h,offset2_ok _ _ _ _,rfl⟩

def RowExclusion (A : State) : Prop :=
  ∃ n : ℕ, ∃ rows : Fin n → RuleRow, ∃ weights : Fin n → ℕ,
    (∀ i, enabled A (rows i)) ∧
    (∑ i, (weights i:ℤ)*rowCost A (rows i)) <
    ∑ k, min 0 (∑ i, (weights i:ℤ)*rowCoeff (rows i) k)

theorem row_exclusion {A : State} (h : RowExclusion A) : Dual A := by
  obtain ⟨n,r,m,h,e⟩ := h
  exact ⟨n,fun i => ⟨rowCoeff (r i),rowCost A (r i),m i⟩,
    fun i => ⟨Int.natCast_nonneg _,coefficients_legal (m i) (h i)⟩,e⟩

theorem extend_match (g : Site → Label) (hg : Function.Injective g) :
    ∃ π : Order23, ∀ i, π (embed i) = g i := by
  have miss : ∃ j, ∀ i, g i ≠ j := by
    by_contra! h
    have he := Fintype.card_le_of_surjective g h
    norm_num [Label,Site] at he
  obtain ⟨j,hj⟩ := miss
  let f := fun i : Label => if h : i.val < 22 then g ⟨i.val,h⟩ else j
  have hi : Function.Injective f := by
    intro a b e
    unfold f at e
    split_ifs at e with ha hb hb
    · exact Fin.ext (congrArg (fun x : Site => x.val) (hg e))
    · exact (hj _ e).elim
    · exact (hj _ e.symm).elim
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  let π : Order23 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨π,fun i => ?_⟩
  change f (embed i) = g i
  simp [f,embed,i.isLt]

def RawMatch (A : State) : Prop :=
  ∃ t ∈ targetFrames, ∃ g : Site → Label, Function.Injective g ∧
    ∃ r : Bool, ∀ i, Assign A r (g i) (labelAt t i)

theorem raw_match {A : State} (h : RawMatch A) : LocalLeaf A := by
  obtain ⟨t,ht,g,hg,b,ok⟩ := h
  obtain ⟨π,hπ⟩ := extend_match g hg
  exact ⟨t,ht,π,b,fun i => by rw [hπ]; exact ok i⟩

end Tammes23.Tree
