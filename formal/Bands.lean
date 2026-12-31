import Forest

/-! # Integer enclosures for the geometry of the free point

An enclosure is an integer midpoint and an integer error, in units of
10^(-50). All products use floor division, with two units of extra
error for the two discarded fractions. No interval library is imported.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Axis Col Label flat centerI)
set_option maxHeartbeats 2100000

structure Band where
  mid : ℤ
  err : ℤ

def den : ℤ := 10^50
theorem den_pos : 0 < den := by decide +kernel
theorem den_real : (0:ℝ) < den := by exact_mod_cast den_pos
def Sat (a : Band) (x : ℝ) := |(den:ℝ)*x-a.mid| ≤ a.err
def lo (a : Band) := a.mid-a.err
def hi (a : Band) := a.mid+a.err
def below (a b : Band) : Prop := hi a < lo b

instance : Add Band := ⟨fun a b => ⟨a.mid+b.mid,a.err+b.err⟩⟩
instance : Sub Band := ⟨fun a b => ⟨a.mid-b.mid,a.err+b.err⟩⟩
def propagated (a b : Band) := |a.mid| * b.err + |b.mid| * a.err + a.err*b.err
instance : Mul Band := ⟨fun a b =>
  ⟨a.mid*b.mid / den, propagated a b / den + 2⟩⟩

variable {a b : Band} {x y : ℝ}

theorem Sat.add (h : Sat a x) (k : Sat b y) : Sat (a+b) (x+y) := by
  change |(den:ℝ)*(x+y)-((a.mid+b.mid:ℤ):ℝ)| ≤ ((a.err+b.err:ℤ):ℝ)
  rw [Int.cast_add,Int.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Sat.sub (h : Sat a x) (k : Sat b y) : Sat (a-b) (x-y) := by
  change |(den:ℝ)*(x-y)-((a.mid-b.mid:ℤ):ℝ)| ≤ ((a.err+b.err:ℤ):ℝ)
  rw [Int.cast_sub,Int.cast_add,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h k)

theorem Sat.mul (h : Sat a x) (k : Sat b y) : Sat (a*b) (x*y) := by
  let u := (den:ℝ)*x-a.mid
  let v := (den:ℝ)*y-b.mid
  have hu : |u| ≤ (a.err:ℝ) := h
  have hv : |v| ≤ (b.err:ℝ) := k
  have e : |(a.mid:ℝ)*v + (b.mid:ℝ)*u + u*v| ≤ (propagated a b:ℝ) := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul,propagated,Int.cast_add,Int.cast_mul,Int.cast_abs]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))
      (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu))
  have eq : (a.mid:ℝ)*v + (b.mid:ℝ)*u + u*v =
      (den:ℝ)*((den:ℝ)*(x*y) - ((a.mid*b.mid:ℤ):ℝ)/den) := by
    have hd := den_real
    simp only [u,v,Int.cast_mul]
    field_simp
    ring
  rw [eq,abs_mul,abs_of_pos den_real,mul_comm] at e
  have lim := (le_div_iff₀ den_real).mpr e
  have fh := Grid.floor_bound (a.mid*b.mid) den_pos
  have fe := Grid.floor_bound (propagated a b) den_pos
  change |(den:ℝ)*(x*y)-((a.mid*b.mid/den:ℤ):ℝ)| ≤ ((propagated a b/den+2:ℤ):ℝ)
  rw [Int.cast_add,Int.cast_ofNat,abs_le]
  rw [abs_le] at lim
  constructor <;> linarith only [lim,fh.1,fh.2,fe.2]

theorem Sat.lt (h : Sat a x) (k : Sat b y) (l : hi a < lo b) : x<y := by
  have h0 : (a.mid:ℝ)+a.err < (b.mid:ℝ)-b.err := by exact_mod_cast l
  apply lt_of_mul_lt_mul_left _ den_real.le
  rw [Sat,abs_le] at h k
  linarith

theorem Sat.pos (h : Sat a x) (l : 0 < lo a) : 0<x := by
  have h0 : (0:ℝ) < (a.mid:ℝ)-a.err := by exact_mod_cast l
  rw [Sat,abs_le] at h
  exact pos_of_mul_pos_right (by linarith : 0 < (den:ℝ)*x) den_real.le

abbrev Tri (α : Type) := α × α × α
abbrev Cube := Tri Band
def Enclosed (u : Cube) (x : V) := Sat u.1 x.1 ∧ Sat u.2.1 x.2.1 ∧ Sat u.2.2 x.2.2
def vadd (u v : Cube) : Cube := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def times (a : Band) (v : Cube) : Cube := (a*v.1,a*v.2.1,a*v.2.2)
def dp (u v : Cube) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cp (x y : Cube) : Cube :=
  (x.2.1*y.2.2-x.2.2*y.2.1,x.2.2*y.1-x.1*y.2.2,x.1*y.2.1-x.2.1*y.1)

variable {u v : Cube} {p q : V}

theorem Enclosed.add (h : Enclosed u p) (k : Enclosed v q) : Enclosed (vadd u v) (p+q) :=
  ⟨h.1.add k.1,h.2.1.add k.2.1,h.2.2.add k.2.2⟩

theorem Enclosed.smul (h : Sat a x) (k : Enclosed v q) : Enclosed (times a v) (x • q) :=
  ⟨h.mul k.1,h.mul k.2.1,h.mul k.2.2⟩

theorem Enclosed.dot (h : Enclosed u p) (k : Enclosed v q) : Sat (dp u v) (inner3 p q) :=
  ((h.1.mul k.1).add (h.2.1.mul k.2.1)).add (h.2.2.mul k.2.2)

theorem Enclosed.cross (h : Enclosed u p) (k : Enclosed v q) :
    Enclosed (cp u v) (Example.turn p q) :=
  ⟨(h.2.1.mul k.2.2).sub (h.2.2.mul k.2.1),(h.2.2.mul k.1).sub (h.1.mul k.2.2),
    (h.1.mul k.2.1).sub (h.2.1.mul k.1)⟩

def place (j : Col) : Band := ⟨centerI j,10^15⟩
def base (i : Site) : Cube := (place (i,0),place (i,1),place (i,2))
def threshold : Band := ⟨7228469848683996668960689935151773*10^16,10^16⟩
def cut : Band := ⟨25*10^45,0⟩

def Located (X : Site → V) := ∀ j, |Example.diff (flat X) j| ≤ 10^15

theorem located_sites {X : Site → V} (h : Located X) (i : Site) :
    Enclosed (base i) (X i) := by
  have hb (a : Axis) : Sat (place (i,a)) (flat X (i,a)) := by
    norm_num [Sat,place,den]
    have e := h (i,a)
    norm_num [Example.diff] at e
    exact e
  exact ⟨hb 0,hb 1,hb 2⟩

theorem located_cosine {c : ℝ} {z : Example.Packing} (h : Example.Realization c z) :
    Sat threshold c := by
  norm_num [Sat,threshold,den,abs_le]
  constructor <;> linarith only [h.1,h.2.1]

theorem cut_box : Sat cut (1/4000) := by norm_num [Sat,cut,den]

end Tammes23.Chamber
