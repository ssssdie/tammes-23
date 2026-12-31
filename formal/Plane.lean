import Representative
import Trimming

/-! # A finite half-plane certificate for each intermediate polygon

The list may describe a segment or a point. A side has two specified
ends. Two supporting rows restrict its line to the indicated interval;
the interval may have length zero. No convex-hull algorithm is trusted
by the statements below. Grid coordinates, normals and offsets are
integers. The interpretation uses real stereographic coordinates.
-/

noncomputable section
namespace Tammes23.Tree
open Finset Grid
set_option maxHeartbeats 1800000

abbrev pt := liftPt Mesh.M
def zz (a b : Pt) := a.1*b.1 + a.2*b.2
def wedge (a b : Pt) := a.1*b.2-a.2*b.1
def det (a b : P) := a.1*b.2-a.2*b.1
def normal (a : Pt) : P := ((Mesh.M:ℝ)*a.1,(Mesh.M:ℝ)*a.2)

structure Wall where
  a : Pt
  b : ℤ

def test (w : Wall) (v : Pt) := zz w.a v + w.b
def value (w : Wall) := level (normal w.a) (w.b:ℝ)

structure Cell where
  n : ℕ
  w : Fin n → Wall
  p : Fin n → Pt
  q : Fin n → Pt
  lo : Pt
  hi : Pt

def Vertex (C : Cell) (v : Pt) := ∃ i, v=C.p i ∨ v=C.q i
def Holds (C : Cell) (x : P) := ∀ i, 0 ≤ value (C.w i) x

structure Valid (C : Cell) : Prop where
  nonempty : 0 < C.n
  balanced : (∑ i, (C.w i).a.1)=0 ∧ (∑ i, (C.w i).a.2)=0
  ends : ∀ i, test (C.w i) (C.p i) = 0 ∧ test (C.w i) (C.q i) = 0
  left : ∀ i, ∃ j, test (C.w j) (C.p i)=0 ∧ 0 < wedge (C.w j).a (C.w i).a
  right : ∀ i, ∃ j, test (C.w j) (C.q i)=0 ∧ wedge (C.w j).a (C.w i).a < 0
  bounds : ∀ v, Vertex C v → Mesh.Inside C.lo C.hi v

theorem value_at (w : Wall) (v : Pt) : value w (pt v) = (test w v:ℝ) := by
  have h := Mesh.mr_pos
  simp only [value,level,normal,form,pt,liftPt,test,zz,Int.cast_mul,Int.cast_add]
  field_simp

theorem wedge_at (x y : Pt) : det (normal x) (normal y) =
    (Mesh.M:ℝ)^2 * (wedge x y:ℝ) := by
  simp only [det,normal,wedge,Int.cast_sub,Int.cast_mul];ring

theorem signed_relation (u v w : P) (x y : P) (a b c : ℝ) :
    det v u*(level w c x-level w c y) =
    det w u*(level v b x-level v b y) - det w v*(level u a x-level u a y) := by
  simp only [level,form,det];ring

theorem unique_xy {u v x y : P} {a b : ℝ} (hd : det v u ≠ 0)
    (h : level u a x = level u a y) (k : level v b x = level v b y) : x=y := by
  have h1 := signed_relation u v (1,0) x y a b 0
  have h2 := signed_relation u v (0,1) x y a b 0
  rw [h,k,sub_self,sub_self,mul_zero,mul_zero,sub_self] at h1 h2
  have ex := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hd)
  have ey := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hd)
  exact Prod.ext (by simpa [level,form] using ex) (by simpa [level,form] using ey)

theorem interval_on_wall {u v w p q x : P} {a b c : ℝ}
    (pos : 0 < det v u) (neg : det w u < 0)
    (up : level u a p=0) (uq : level u a q=0)
    (vp : level v b p=0) (wq : level w c q=0)
    (ux : level u a x=0) (vx : 0 ≤ level v b x) (wx : 0 ≤ level w c x) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = along p q t := by
  have rel := signed_relation u v w x q a b c
  rw [ux,uq,wq,sub_zero,sub_self,mul_zero,sub_zero] at rel
  have le : level v b x ≤ level v b q := by
    by_contra! h
    exact (mul_neg_of_neg_of_pos neg (sub_pos.mpr h)).not_ge
      (rel ▸ mul_nonneg pos.le wx)
  rcases (vx.trans le).eq_or_lt with h|h
  · refine ⟨0,le_rfl,by norm_num,unique_xy (a:=a) (b:=b) pos.ne' ?_ ?_⟩
    · rw [along_level,up,uq,ux];norm_num [interp]
    · rw [along_level,vp];norm_num [interp];linarith
  · refine ⟨level v b x/level v b q,div_nonneg vx h.le,(div_le_one h).mpr le,
      unique_xy (a:=a) (b:=b) pos.ne' ?_ ?_⟩
    · rw [along_level,up,uq,ux];simp [interp]
    · rw [along_level,vp];simp [interp,h.ne']

variable {C : Cell}

theorem Valid.side (ok : Valid C) (x : P) (inside : Holds C x) (i : Fin C.n)
    (hi : value (C.w i) x = 0) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = along (pt (C.p i)) (pt (C.q i)) t := by
  obtain ⟨j,hj,lj⟩ := ok.left i
  obtain ⟨k,hk,rk⟩ := ok.right i
  have l : 0 < det (normal (C.w j).a) (normal (C.w i).a) := by
    rw [wedge_at]
    exact mul_pos (pow_pos Mesh.mr_pos _) (by exact_mod_cast lj)
  have r : det (normal (C.w k).a) (normal (C.w i).a) < 0 := by
    rw [wedge_at]
    exact mul_neg_of_pos_of_neg (pow_pos Mesh.mr_pos _) (by exact_mod_cast rk)
  have z (w : Wall) (p : Pt) (h : test w p=0) : value w (pt p) = 0 := by
    rw [value_at,h,Int.cast_zero]
  exact interval_on_wall l r (z _ _ (ok.ends i).1) (z _ _ (ok.ends i).2) (z _ _ hj)
    (z _ _ hk) hi (inside j) (inside k)

theorem Valid.bounded (ok : Valid C) (d : P) (hd : d ≠ (0,0)) :
    ∃ i, form (normal (C.w i).a) d < 0 := by
  by_contra! h
  have bal : (∑ i, form (normal (C.w i).a) d) = 0 := by
    simp only [form,normal,sum_add_distrib,← sum_mul,← mul_sum,← Int.cast_sum,
      ok.balanced.1,ok.balanced.2,Int.cast_zero,mul_zero,zero_mul,add_zero]
  have all (i : Fin C.n) : level (normal (C.w i).a) 0 d =
      level (normal (C.w i).a) 0 (0,0) := by
    have e := single_le_sum (f:=fun j => form (normal (C.w j).a) d) (fun j _ => h j) (mem_univ i)
    rw [bal] at e
    have he : form (normal (C.w i).a) d = 0 := le_antisymm e (h i)
    rw [level,level,he]; simp [form]
  let i : Fin C.n := ⟨0,ok.nonempty⟩
  obtain ⟨j,_,hj⟩ := ok.left i
  have hp : 0 < det (normal (C.w j).a) (normal (C.w i).a) := by
    rw [wedge_at]; exact mul_pos (pow_pos Mesh.mr_pos _) (by exact_mod_cast hj)
  exact hd (unique_xy hp.ne' (all i) (all j))

end Tammes23.Tree
