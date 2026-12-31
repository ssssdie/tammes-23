import Bands

/-! # A short dual proof that a cut polyhedron misses the unit sphere

The witness is a collection of triples with neighbors. It need not be
assumed to be a triangulation, or even to describe a bounded set. At a
maximizer of a linear functional among the proposed vertices, three
comparisons imply that the functional is in the cone of the active rows.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Label Site turn dot_addL dot_mulL dot_addR dot_mulR dot_subR dot_subL
  swap_pair nz_length)
set_option maxHeartbeats 2400000

abbrev Facet := Fin 42
abbrev Face := Tri Label
structure Rows (U T : Type) where
  a : Label → U
  b : Label → T

abbrev RealRows := Rows V ℝ
abbrev IntRows := Rows Cube Band

abbrev member (i : Label) (f : Face) := i=f.1 ∨ i=f.2.1 ∨ i=f.2.2
def vol (a b c : V) := inner3 a (turn b c)
def numerator (a b c : V) (d e f : ℝ) :=
  d • turn b c + e • turn c a + f • turn a b
def orient (R : RealRows) (t : Face) := vol (R.a t.1) (R.a t.2.1) (R.a t.2.2)
def num (R : RealRows) (t : Face) := numerator (R.a t.1) (R.a t.2.1) (R.a t.2.2)
  (R.b t.1) (R.b t.2.1) (R.b t.2.2)
def corner (R : RealRows) (t : Face) := (orient R t)⁻¹ • num R t

theorem cycle (a b c : V) : vol a b c = vol b c a := by
  simp only [vol,inner3,turn];ring

theorem frame_identity (a b c y z : V) : vol a b c * inner3 y z =
    inner3 a z * inner3 y (turn b c) + inner3 b z * inner3 y (turn c a) +
    inner3 c z * inner3 y (turn a b) := by
  simp only [vol,inner3,turn];ring

theorem cramer (a b c : V) (d e f : ℝ) :
    inner3 a (numerator a b c d e f) = vol a b c*d ∧
    inner3 b (numerator a b c d e f) = vol a b c*e ∧
    inner3 c (numerator a b c d e f) = vol a b c*f := by
  simp only [vol,numerator,dot_addR,dot_mulR]
  simp only [inner3,turn]
  constructor
  · ring
  constructor <;> ring

theorem touches {R : RealRows} {t : Face} (h : 0 < orient R t)
    {i : Label} (hi : member i t) : inner3 (R.a i) (corner R t) = R.b i := by
  have eq : inner3 (R.a i) (num R t) = orient R t * R.b i := by
    have hh := cramer (R.a t.1) (R.a t.2.1) (R.a t.2.2) (R.b t.1) (R.b t.2.1) (R.b t.2.2)
    rcases hi with rfl|rfl|rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  rw [corner,dot_mulR,eq,inv_mul_cancel_left₀ h.ne']

theorem cone_from_neighbor {a b c u v y : V}
    (h : 0 < vol a b c) (ha : inner3 a v < inner3 a u)
    (hb : inner3 b v = inner3 b u) (hc : inner3 c v = inner3 c u)
    (hy : inner3 y v ≤ inner3 y u) : 0 ≤ inner3 y (turn b c) := by
  have eq := frame_identity a b c y (u-v)
  rw [dot_subR,dot_subR,dot_subR,dot_subR,hb,hc,sub_self,sub_self,zero_mul,
    zero_mul,add_zero,add_zero] at eq
  exact nonneg_of_mul_nonneg_right
    (eq ▸ mul_nonneg h.le (sub_nonneg.mpr hy)) (sub_pos.mpr ha)

def Neighbor (R : RealRows) (f : Facet → Face) (i j k : Label) : Prop :=
  ∃ m, member j (f m) ∧ member k (f m) ∧ inner3 (R.a i) (corner R (f m)) < R.b i

def Cover (R : RealRows) (f : Facet → Face) := ∀ m,
  let t := f m
  0 < orient R t ∧ sq3 (corner R t) < 1 ∧
  Neighbor R f t.1 t.2.1 t.2.2 ∧ Neighbor R f t.2.1 t.2.2 t.1 ∧ Neighbor R f t.2.2 t.1 t.2.1

theorem dual_cover {R : RealRows} {f : Facet → Face} (ok : Cover R f)
    {y : V} (unit : sq3 y=1) (all : ∀ i, inner3 (R.a i) y ≤ R.b i) : False := by
  obtain ⟨m,_,maximum⟩ := Finset.exists_max_image Finset.univ (fun i => inner3 y (corner R (f i)))
    Finset.univ_nonempty
  let v := corner R (f m)
  obtain ⟨hd,hn,h1,h2,h3⟩ := ok m
  have bound (i j k : Label) (hi : member i (f m)) (hj : member j (f m)) (hk : member k (f m))
      (h : 0 < vol (R.a i) (R.a j) (R.a k)) (e : Neighbor R f i j k) :
      inner3 (R.a i) (y-v) * inner3 y (turn (R.a j) (R.a k)) ≤ 0 := by
    obtain ⟨n,nj,nk,lt⟩ := e
    have hn' := (ok n).1
    have up := touches hd hi
    rw [dot_subR]
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((all i).trans_eq up.symm)) ?_
    exact cone_from_neighbor h (lt.trans_eq up.symm)
      ((touches hn' nj).trans (touches hd hj).symm)
      ((touches hn' nk).trans (touches hd hk).symm) (maximum n (Finset.mem_univ _))
  let a := (f m).1
  let b := (f m).2.1
  let c := (f m).2.2
  have ha : member a (f m) := Or.inl rfl
  have hb : member b (f m) := Or.inr (Or.inl rfl)
  have hc : member c (f m) := Or.inr (Or.inr rfl)
  have rot : 0 < vol (R.a b) (R.a c) (R.a a) :=
    hd.trans_eq (cycle (R.a a) (R.a b) (R.a c))
  have rot' := rot.trans_eq (cycle _ _ _)
  have lim : inner3 y (y-v) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hd
    unfold orient
    rw [frame_identity]
    exact add_nonpos (add_nonpos (bound _ _ _ ha hb hc hd h1) (bound _ _ _ hb hc ha rot h2))
      (bound _ _ _ hc ha hb rot' h3)
  have pos := nz_length (y-v)
  change sq3 v < 1 at hn
  simp only [sq3,dot_subL,dot_subR,swap_pair v y] at pos unit hn lim
  linarith only [pos,unit,hn,lim]

end Tammes23.Chamber
