import Plane

/-! # Integer trimming rule for any concave lower score

It is enough to check integer signs and cleared products on each side.
The successor may be larger than the original polygon in other directions.
-/

noncomputable section
namespace Tammes23.Tree
open Finset Grid
set_option maxHeartbeats 2000000

/-- A table at vertices. Entries away from the endpoints have no effect. -/
abbrev Sheet := List (Pt × ℤ)
def entry (s : Sheet) (v : Pt) : ℤ := (s.lookup v).getD 0

def Each (C : Cell) (p : Pt → Prop) := ∀ i, p (C.p i) ∧ p (C.q i)
def Trivial (C : Cell) (s : Sheet) := Each C fun v => 0 < entry s v

structure Retained (u v a b : ℤ) : Prop where
  left : u ≤ 0 → 0 ≤ a
  right : v ≤ 0 → 0 ≤ b
  cutAB : u ≤ 0 → 0 < v → 0 ≤ v*a - u*b
  cutBA : v ≤ 0 → 0 < u → 0 ≤ u*b - v*a

def Encloses (C D : Cell) (s : Sheet) := ∀ i j,
  Retained (entry s (C.p i)) (entry s (C.q i)) (test (D.w j) (C.p i)) (test (D.w j) (C.q i))

def LowerAt (C : Cell) (s : Sheet) (g : P → ℝ) :=
  ∀ v, Vertex C v → (entry s v:ℝ) ≤ g (pt v)

variable {C D : Cell} {s : Sheet} {x : P} {g : P → ℝ}

theorem Each.on {p : Pt → Prop} (h : Each C p) {v : Pt} (hv : Vertex C v) : p v := by
  obtain ⟨i,hv⟩ := hv
  rcases hv with rfl|rfl
  · exact (h i).1
  · exact (h i).2

theorem vleft (C : Cell) (i : Fin C.n) : Vertex C (C.p i) := ⟨i,Or.inl rfl⟩
theorem vright (C : Cell) (i : Fin C.n) : Vertex C (C.q i) := ⟨i,Or.inr rfl⟩

theorem retained_real {u v a b : ℤ} (h : Retained u v a b) :
    EdgeTest (u:ℝ) (v:ℝ) (a:ℝ) (b:ℝ) := by
  constructor
  · intro hu;exact_mod_cast h.left (by exact_mod_cast hu)
  · intro hv;exact_mod_cast h.right (by exact_mod_cast hv)
  · intro hu hv;exact_mod_cast h.cutAB (by exact_mod_cast hu) (by exact_mod_cast hv)
  · intro hv hu;exact_mod_cast h.cutBA (by exact_mod_cast hv) (by exact_mod_cast hu)

theorem trim_valid (ok : Valid C) (inside : Holds C x) (hg : ConcaveScore g)
    (lb : LowerAt C s g) (feas : g x ≤ 0) (testOK : Encloses C D s) : Holds D x := by
  intro j
  refine trim_support (n:=fun i => normal (C.w i).a) (c:=fun i => ((C.w i).b:ℝ))
    (p:=fun i => pt (C.p i)) (q:=fun i => pt (C.q i))
    (f:=fun i => (entry s (C.p i):ℝ)) (r:=fun i => (entry s (C.q i):ℝ))
    hg ok.bounded ok.side (fun i => lb _ (vleft _ i)) (fun i => lb _ (vright _ i))
    (a:=normal (D.w j).a) (b:=(D.w j).b) ?_ inside feas
  intro i
  change EdgeTest _ _ (value (D.w j) (pt (C.p i))) (value (D.w j) (pt (C.q i)))
  rw [value_at,value_at]
  exact retained_real (testOK i j)

theorem vertex_has_small (ok : Valid C) (inside : Holds C x) (hg : ConcaveScore g) :
    ∃ v, Vertex C v ∧ g (pt v) ≤ g x := by
  by_contra! bad
  let h (z : P) := g z - g x
  have hc : ConcaveScore h := by
    intro p q t ht hu
    have he := hg p q t ht hu
    unfold h interp at *
    linarith
  have pos (v : Pt) (hv : Vertex C v) : 0 < h (pt v) := sub_pos.mpr (bad v hv)
  have imp : 0 ≤ level (0,0) (-1) x := by
    refine trim_support (n:=fun i => normal (C.w i).a) (c:=fun i => ((C.w i).b:ℝ))
      (p:=fun i => pt (C.p i)) (q:=fun i => pt (C.q i))
      (f:=fun i => h (pt (C.p i))) (r:=fun i => h (pt (C.q i)))
      hc ok.bounded ok.side (fun _ => le_rfl) (fun _ => le_rfl) ?_ inside (sub_nonpos.mpr le_rfl)
    intro i
    have l := pos _ (vleft C i)
    have r := pos _ (vright C i)
    constructor <;> intro hn <;> linarith
  norm_num [level,form] at imp

theorem vertex_min (ok : Valid C) (inside : Holds C x) (hg : ConcaveScore g)
    {m : ℝ} (lb : ∀ v, Vertex C v → m ≤ g (pt v)) : m ≤ g x := by
  obtain ⟨v,hv,he⟩ := vertex_has_small ok inside hg
  exact (lb _ hv).trans he

theorem empty_valid (ok : Valid C) (inside : Holds C x) (hg : ConcaveScore g)
    (lb : LowerAt C s g) (feas : g x ≤ 0) (bad : Trivial C s) : False := by
  obtain ⟨v,hv,he⟩ := vertex_has_small ok inside hg
  have hp : 0 < (entry s v:ℝ) := by exact_mod_cast Each.on bad hv
  exact hp.not_ge ((lb _ hv).trans (he.trans feas))

theorem inside_box (ok : Valid C) (inside : Holds C x) : InBox (pt C.lo) (pt C.hi) x := by
  have bounds (v : Pt) (h : Vertex C v) : InBox (pt C.lo) (pt C.hi) (pt v) :=
    Mesh.in_box (ok.bounds _ h)
  have aux (a : P) (m : ℝ) (h : ∀ v, Vertex C v → m ≤ form a (pt v)) :
      m ≤ form a x := by
    have z := vertex_min ok inside (affine_concave a 0) (m:=m)
      (fun v hv => by simpa [level] using h v hv)
    simpa [level] using z
  refine ⟨?_,?_,?_,?_⟩
  · simpa [form] using aux (1,0) (pt C.lo).1 (fun v hv => by simpa [form] using (bounds v hv).1)
  · simpa [form] using aux (-1,0) (-(pt C.hi).1)
      (fun v hv => by simpa [form] using (bounds v hv).2.1)
  · simpa [form] using aux (0,1) (pt C.lo).2
      (fun v hv => by simpa [form] using (bounds v hv).2.2.1)
  · simpa [form] using aux (0,-1) (-(pt C.hi).2)
      (fun v hv => by simpa [form] using (bounds v hv).2.2.2)

theorem concave_scale {d : ℝ} (hd : 0 ≤ d) (hg : ConcaveScore g) :
    ConcaveScore (fun y => d*g y) := by
  intro a b t ht hu
  have h := mul_le_mul_of_nonneg_left (hg a b t ht hu) hd
  unfold interp at *
  linarith

end Tammes23.Tree
