import Polygon

/-! # Integer scores and the absolute-value test in the replay

This establishes the finite rule for a checked output without relying
on the intersection routine, rounding routine, or convex-hull algorithm.
The paired scores minimize the same rounded term in the two directions
but use different curvature corrections.
-/

noncomputable section
namespace Tammes23.Tree
open Grid
open Example (Free)
set_option maxHeartbeats 2000000

def cornersOf (C : Cell) := List.ofFn C.p ++ List.ofFn C.q
def record (C : Cell) (f : Pt → ℤ) : Sheet := (cornersOf C).map fun v => (v,f v)

theorem occurs {C : Cell} {v : Pt} (h : Vertex C v) : v ∈ cornersOf C := by
  obtain ⟨i,h|h⟩ := h
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,h.symm⟩)
  · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,h.symm⟩)

theorem table_lookup (vs : List Pt) (f : Pt → ℤ) (v : Pt) (hv : v ∈ vs) :
    (vs.map fun x => (x,f x)).lookup v = some (f v) := by
  induction vs with
  | nil => simp at hv
  | cons a l ih =>
    by_cases he : v=a
    · subst a; simp
    · have hm := (List.mem_cons.mp hv).resolve_left he
      have hh : (v == a) = false := by simpa using he
      simp [List.lookup,hh,ih hm]

theorem on_record {C : Cell} {v : Pt} (f : Pt → ℤ) (h : Vertex C v) :
    entry (record C f) v = f v := by
  simp only [entry,record,table_lookup _ f v (occurs h),Option.getD_some]

theorem chart_each {C : Cell} {f : Pt → ℤ} {p : Pt → ℤ → Prop}
    (h : ∀ v ∈ cornersOf C, p v (f v)) :
    Each C (fun v => p v (entry (record C f) v)) := by
  intro i
  dsimp only
  rw [on_record f (vleft C i),on_record f (vright C i)]
  exact ⟨h _ (occurs (vleft C i)),h _ (occurs (vright C i))⟩

def minScore (g : Pt → ℤ) (l : List Pt) : ℤ :=
  l.foldr (fun u m => min (g u) m) (2^63-1)

theorem minScore_le (g : Pt → ℤ) {l : List Pt} {v : Pt} (h : v ∈ l) :
    minScore g l ≤ g v := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change min (g a) (minScore g l) ≤ g v
    rcases List.mem_cons.mp h with rfl|hv
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hv)

def beforePenalty (rev : Bool) (v w : Pt) :=
  if rev then pair Mesh.K Mesh.S Mesh.M w v else pair Mesh.K Mesh.S Mesh.M v w

def minPair (rev : Bool) (D : Cell) (v : Pt) :=
  minScore (beforePenalty rev v) (cornersOf D) -
    penalty Mesh.K Mesh.S Mesh.M v D.hi D.lo

theorem minPair_le (rev : Bool) {D : Cell} (v w : Pt) (h : Vertex D w) :
    minPair rev D v ≤ integerPair rev D v w := by
  exact sub_le_sub (minScore_le (beforePenalty rev v) (occurs h)) le_rfl

inductive BoundAt (A : State) (i : Free) : (Pt → ℤ) → Prop
  | unary {w : Wall} (hw : Available A i w) : BoundAt A i (test w)
  | pair {j : Free} (ne : i ≠ j) (rev : Bool) : BoundAt A i (minPair rev (A.box j))

theorem bound_justified {A : State} {i : Free} {f : Pt → ℤ} (h : BoundAt A i f) :
    Justified A i (record (A.box i) f) := by
  cases h with
  | @unary w hw =>
    exact Or.inl ⟨w,hw,chart_each (p:=fun v z => z ≤ test w v) (fun _ _ => le_rfl)⟩
  | @pair j ne rev =>
    refine Or.inr ⟨j,ne,rev,?_⟩
    let C := A.box i
    let D := A.box j
    have go (v : Pt) (hv : Vertex C v) :
        Each D (fun w => entry (record C (minPair rev D)) v ≤ integerPair rev D v w) := by
      rw [on_record _ hv]
      intro k
      exact ⟨minPair_le rev v _ (vleft D k),minPair_le rev v _ (vright D k)⟩
    intro k
    exact ⟨go _ (vleft C k),go _ (vright C k)⟩

def Changed (u v : ℤ) := (u ≤ 0 ∧ 0 < v) ∨ (v ≤ 0 ∧ 0 < u)

/-- The retained endpoint and rational crossing checks on the output rows.
    The absolute values are exactly the cross-products in Poly::retained. -/
def Takes (C D : Cell) (f : Pt → ℤ) : Prop :=
  ∀ j, (∀ v ∈ cornersOf C, f v ≤ 0 → 0 ≤ test (D.w j) v) ∧
       ∀ i, Changed (f (C.p i)) (f (C.q i)) →
         0 ≤ |f (C.p i)| * test (D.w j) (C.q i) + |f (C.q i)| * test (D.w j) (C.p i)

theorem signs_cleared {u v a b : ℤ} (left : u ≤ 0 → 0 ≤ a) (right : v ≤ 0 → 0 ≤ b)
    (cross : Changed u v → 0 ≤ |u| * b + |v| * a) : Retained u v a b := by
  refine ⟨left,right,?_,?_⟩
  · intro h k
    have hx := cross (Or.inl ⟨h,k⟩)
    rw [abs_of_nonpos h,abs_of_pos k] at hx
    linarith
  · intro h k
    have hx := cross (Or.inr ⟨h,k⟩)
    rw [abs_of_pos k,abs_of_nonpos h] at hx
    linarith

theorem takes_encloses {C D : Cell} {f : Pt → ℤ} (h : Takes C D f) :
    Encloses C D (record C f) := by
  intro i j
  rw [on_record f (vleft C i),on_record f (vright C i)]
  exact signs_cleared ((h j).1 _ (occurs (vleft C i)))
    ((h j).1 _ (occurs (vright C i))) ((h j).2 i)

theorem before_empty {A : State} {i : Free} {f : Pt → ℤ} (h : BoundAt A i f)
    (e : ∀ v ∈ cornersOf (A.box i), 0 < f v) : Derives A :=
  Derives.empty (bound_justified h) (chart_each (p:=fun _ z => 0 < z) e)

theorem zero_reset {C D : Cell} (h : ∀ j, ∀ v ∈ cornersOf C, 0 ≤ test (D.w j) v) :
    Takes C D (test blank) := by
  intro j
  refine ⟨fun v hv _ => h j v hv,?_⟩
  simp [Changed,blank,test,zz]

end Tammes23.Tree
