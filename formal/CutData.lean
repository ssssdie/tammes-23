import SupportCover

/-! # Forty-two triples for the cut at total slack 1/4000

Each entry lists three rows with positive determinant followed by the
indices of three comparison triples. The 23rd row is the cut, not a
constraint from the movable site. The table is a proposal only.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Label Site Axis turn)
set_option maxHeartbeats 1800000

def facets : List (Face × Tri Facet) := [
  ((0,6,4),(16,1,4)), ((0,4,7),(17,2,0)), ((0,7,5),(19,3,1)),
  ((0,5,12),(23,4,2)), ((0,12,6),(12,0,3)), ((1,6,2),(12,6,7)),
  ((1,2,10),(10,8,5)), ((1,14,6),(16,5,9)), ((1,10,15),(32,9,6)),
  ((1,15,14),(34,7,8)), ((2,3,10),(13,6,11)), ((2,12,3),(14,10,12)),
  ((2,6,12),(4,11,5)), ((3,19,10),(33,10,15)), ((3,12,18),(23,15,11)),
  ((3,18,19),(28,13,14)), ((4,6,14),(7,18,0)), ((4,11,7),(25,1,18)),
  ((4,14,11),(34,17,16)), ((5,7,16),(25,24,2)), ((5,9,8),(26,21,22)),
  ((5,8,18),(28,23,20)), ((5,22,9),(31,20,24)), ((5,18,12),(14,3,21)),
  ((5,16,22),(31,22,19)), ((7,11,16),(36,19,17)), ((8,9,13),(29,27,20)),
  ((8,13,19),(37,28,26)), ((8,19,18),(15,21,27)), ((9,20,13),(39,26,30)),
  ((9,16,20),(36,29,31)), ((9,22,16),(24,30,22)), ((10,17,15),(40,8,33)),
  ((10,19,17),(37,32,13)), ((11,14,15),(9,35,18)), ((11,15,20),(41,36,34)),
  ((11,20,16),(30,25,35)), ((13,17,19),(33,27,38)), ((13,21,17),(40,37,39)),
  ((13,20,21),(41,38,29)), ((15,17,21),(38,41,32)), ((15,21,20),(39,35,40))]

def data (i : Facet) := facets.getD i.val ((0,0,0),(0,0,0))
def face (i : Facet) := (data i).1
def neighbors (i : Facet) := (data i).2

def planeRows (X : Site → V) (c : ℝ) : RealRows :=
  ⟨fun i => if h : i.val<22 then X ⟨i.val,h⟩ else X 5+X 16+X 9,
   fun i => if i.val<22 then c else c+c+c-1/4000⟩

def boxRows : IntRows :=
  ⟨fun i => if h : i.val<22 then base ⟨i.val,h⟩ else vadd (vadd (base 5) (base 16)) (base 9),
   fun i => if i.val<22 then threshold else threshold+threshold+threshold-cut⟩

def bvol (a b c : Cube) := dp a (cp b c)
def bnum (a b c : Cube) (d e f : Band) :=
  vadd (vadd (times d (cp b c)) (times e (cp c a))) (times f (cp a b))
def volAt (B : IntRows) (t : Face) := bvol (B.a t.1) (B.a t.2.1) (B.a t.2.2)
def numAt (B : IntRows) (t : Face) := bnum (B.a t.1) (B.a t.2.1) (B.a t.2.2)
  (B.b t.1) (B.b t.2.1) (B.b t.2.2)

def Encloses (B : IntRows) (R : RealRows) := ∀ i, Enclosed (B.a i) (R.a i) ∧ Sat (B.b i) (R.b i)

theorem rows_valid {X : Site → V} {c : ℝ} (h : Located X) (hc : Sat threshold c) :
    Encloses boxRows (planeRows X c) := by
  intro i
  unfold boxRows planeRows
  dsimp
  split_ifs
  · exact ⟨located_sites h _,hc⟩
  · exact ⟨((located_sites h _).add (located_sites h _)).add (located_sites h _),
      ((hc.add hc).add hc).sub cut_box⟩

variable {B : IntRows} {R : RealRows}

theorem Encloses.det (h : Encloses B R) (t : Face) : Sat (volAt B t) (orient R t) :=
  (h _).1.dot ((h _).1.cross (h _).1)

theorem Encloses.num (h : Encloses B R) (t : Face) : Enclosed (numAt B t) (num R t) :=
  ((Enclosed.smul (h _).2 ((h _).1.cross (h _).1)).add
    (Enclosed.smul (h _).2 ((h _).1.cross (h _).1))).add
    (Enclosed.smul (h _).2 ((h _).1.cross (h _).1))

abbrev Adjacent (B : IntRows) (i j k : Label) (m : Facet) :=
  member j (face m) ∧ member k (face m) ∧
  hi (dp (B.a i) (numAt B (face m))) < lo (B.b i * volAt B (face m))

abbrev Inside (B : IntRows) (i : Facet) :=
  0 < lo (volAt B (face i)) ∧
  hi (dp (numAt B (face i)) (numAt B (face i))) < lo (volAt B (face i)*volAt B (face i))

abbrev Checked (B : IntRows) (i : Facet) :=
  Inside B i ∧
  Adjacent B (face i).1 (face i).2.1 (face i).2.2 (neighbors i).1 ∧
  Adjacent B (face i).2.1 (face i).2.2 (face i).1 (neighbors i).2.1 ∧
  Adjacent B (face i).2.2 (face i).1 (face i).2.1 (neighbors i).2.2

theorem neighbor_valid (h : Encloses B R) {i j k : Label} {m : Facet}
    (oriented : Inside B m) (checked : Adjacent B i j k m) : Neighbor R face i j k := by
  refine ⟨m,checked.1,checked.2.1,?_⟩
  have d := (h.det (face m)).pos oriented.1
  have lt := ((h i).1.dot (h.num (face m))).lt ((h i).2.mul (h.det (face m))) checked.2.2
  rw [corner,Example.dot_mulR,inv_mul_lt_iff₀ d,mul_comm (orient R _)]
  exact lt

theorem cut_cover (h : Encloses B R) (table : ∀ i, Checked B i) : Cover R face := by
  intro i
  obtain ⟨pos,norm⟩ := (table i).1
  have d := (h.det (face i)).pos pos
  obtain ⟨l,m,r⟩ := (table i).2
  refine ⟨d,?_,neighbor_valid h (table _).1 l,neighbor_valid h (table _).1 m,
    neighbor_valid h (table _).1 r⟩
  have lt := ((h.num (face i)).dot (h.num (face i))).lt ((h.det _).mul (h.det _)) norm
  simp only [sq3,corner,Example.dot_mulL,Example.dot_mulR]
  rw [inv_mul_lt_iff₀ d,inv_mul_lt_iff₀ d,mul_one]
  exact lt

end Tammes23.Chamber
