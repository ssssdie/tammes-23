import LeafRows

/-! # From destructive stack transitions to a forest

A stack records only outstanding states. In particular there is no
separate assumption about tree completeness. A trace may change boxes
or marks at the top, replace the top by two children, or pop it after
one of the leaf checks. Starting with one root, the empty final stack
proves the whole root. A stream then moves to the next required rank.
The proof does not require any particular propagation schedule.
-/

noncomputable section
namespace Tammes23.Tree
open Grid
open Example (Free)
set_option maxHeartbeats 2000000

structure Snapshot where
  poly : Free → Shape
  tags : Finset (Free × Mark)

def snapshotState (s : Snapshot) : State := ⟨fun i => shapeCell (s.poly i),s.tags⟩
def audited (s : Snapshot) : Prop := ∀ i, turnsOK (s.poly i)

theorem audited_valid {s : Snapshot} (h : audited s) : Checked (snapshotState s) :=
  fun i => shape_valid _ (h i)

/-- A pair update uses one common pre-state. A mark-only update
    leaves every polygon unchanged. A box reset uses the zero score. -/
def Update (A B : State) := TagsOK A B ∧ ∀ i, B.box i = A.box i ∨
  ∃ f, BoundAt A i f ∧ Takes (A.box i) (B.box i) f

theorem update_batch {A B : State} (h : Update A B) : Batch A B := by
  refine ⟨h.1,fun i => ?_⟩
  rcases h.2 i with he|⟨f,hf,hkeep⟩
  · exact Or.inl he
  · exact Or.inr ⟨record _ f,bound_justified hf,takes_encloses hkeep⟩

def Half (A B : State) (i : Free) (w : Wall) :=
  TagsOK A B ∧ (∀ j, j ≠ i → B.box j=A.box j) ∧
  Takes (A.box i) (B.box i) (test w)

theorem half_child {A B : State} {i : Free} {w : Wall} (h : Half A B i w) :
    Child A B i w :=
  ⟨h.1,h.2.1,record _ (test w),
   chart_each (p:=fun v z => z ≤ test w v) (fun _ _ => le_rfl),takes_encloses h.2.2⟩

inductive Pop (A : State) : Prop
  | missing {m} (h : Missing A m)
  | empty {i f} (h : BoundAt A i f) (pos : ∀ v ∈ cornersOf (A.box i), 0 < f v)
  | dual (h : RowExclusion A)
  | hit (h : RawMatch A)

theorem pop_derives {A : State} (h : Pop A) : Derives A := by
  cases h with
  | missing h => exact .missing h
  | empty h pos => exact before_empty h pos
  | dual h => exact .dual (row_exclusion h)
  | hit h => exact .hit (raw_match h)

inductive Action : List Snapshot → List Snapshot → Prop
  | pop {s l} (h : Pop (snapshotState s)) :
      Action (s::l) l
  | replace {s t l} (h : Update (snapshotState s) (snapshotState t)) (ok : audited t) :
      Action (s::l) (t::l)
  | split {s t u l i w}
      (lo : Half (snapshotState s) (snapshotState t) i w)
      (hi : Half (snapshotState s) (snapshotState u) i (opposite w))
      (ok : audited t) (ok' : audited u) :
      Action (s::l) (t::u::l)

def solved (stack : List Snapshot) := ∀ s ∈ stack, Derives (snapshotState s)

theorem action_back {l l' : List Snapshot} (h : Action l l') (hs : solved l') : solved l := by
  cases h with
  | @pop s l h =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact pop_derives h
    · exact hs _ ha
  | @replace s t l h ok =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .step (update_batch h) (audited_valid ok) (hs t List.mem_cons_self)
    · exact hs _ (List.mem_cons_of_mem _ ha)
  | @split s t u l i w hl hr ok ok' =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .fork (half_child hl) (half_child hr) (audited_valid ok) (audited_valid ok')
        (hs t List.mem_cons_self) (hs u (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))

def Run (r : ℕ) : Prop :=
  ∃ g : Free → Fin 28, Function.Injective g ∧ Mesh.unpack 0 28 21 r = Mesh.occupied g ∧
  ∃ s : Snapshot, s.tags = ∅ ∧
    (∀ i, Enters ((snapshotState s).box i) (g i)) ∧ audited s ∧
    Relation.ReflTransGen Action [s] []

theorem run_root {r : ℕ} (run : Run r) : Root r := by
  obtain ⟨g,hg,hu,s,ht,he,ok,trace⟩ := run
  have back (a b) (h : Relation.ReflTransGen Action a b) : solved b → solved a := by
    induction h with
    | refl => exact id
    | tail _ h ih => exact fun hb => ih (action_back h hb)
  have hs := back _ _ trace (by simp [solved])
  exact ⟨g,hg,hu,snapshotState s,ht,he,audited_valid ok,hs s List.mem_cons_self⟩

/-- A stream cannot finish early or omit an intermediate rank. -/
inductive StreamOK (m : ℕ) : ℕ → Prop
  | done {r} (h : 1184040 ≤ r) : StreamOK m r
  | next {r} (h : r < 1184040) (run : Run r) (tail : StreamOK m (r+m)) : StreamOK m r

def Replay (m : ℕ) : Prop := 0 < m ∧ ∀ r < m, StreamOK m r

theorem stream_root {m r : ℕ} (h : StreamOK m r) (j : ℕ) (bound : r+m*j < 1184040) :
    Root (r+m*j) := by
  induction j generalizing r with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at bound ⊢
    cases h with
    | done he => omega
    | next _ run _ => exact run_root run
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc, Nat.add_right_comm] at bound ⊢
    cases h with
    | done he => omega
    | next _ _ tail => exact ih tail bound

/-- It suffices to justify the actual integer stack events in each file.
    Parsing, execution and the Rust implementation remain external. -/
theorem replay_forest {m : ℕ} (verified : Replay m) : Forest := by
  intro r hr
  obtain ⟨hm,eq⟩ := Mesh.residue_partition r m verified.1
  rw [eq]
  exact stream_root (verified.2 _ hm) _ (eq ▸ hr)

end Tammes23.Tree
