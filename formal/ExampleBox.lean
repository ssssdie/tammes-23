import ExampleData
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-! # A fixed point on an affine box

The variables are w : Fin 55 → ℝ with ‖w‖∞ ≤ 1. A scalar is represented
by an integer affine form divided by 10^50. For each prescribed dot
product the unscaled residual is a quadratic whose linear part differs
little from 10^61 times one coordinate. This is a *right* preconditioner:
a fixed point solves the original equations without any nonsingularity
assumption about the proposed array.
-/

noncomputable section
open Finset Metric
namespace Tammes23.Example

set_option maxRecDepth 5000

abbrev W := Idx → ℝ
abbrev Coeff := Idx → ℤ

structure Aff where
  b : ℤ
  a : Coeff

abbrev Triple := Aff × Aff × Aff

structure Eqn where
  p : Triple
  q : Triple
  t : Aff

def lin (a : Coeff) (w : W) : ℝ := ∑ i, (a i : ℝ)*w i
def val (a : Aff) (w : W) : ℝ := (a.b + lin a.a w)/10^50
def vec (x : Triple) (w : W) : V := (val x.1 w,val x.2.1 w,val x.2.2 w)

def constant (e : Eqn) : ℤ :=
  e.p.1.b*e.q.1.b + e.p.2.1.b*e.q.2.1.b + e.p.2.2.b*e.q.2.2.b - 10^50*e.t.b

def mixed (a b : Aff) (i : Idx) := a.b*b.a i+b.b*a.a i

def discrepancy (e : Eqn) (k i : Idx) : ℤ :=
  mixed e.p.1 e.q.1 i + mixed e.p.2.1 e.q.2.1 i + mixed e.p.2.2 e.q.2.2 i -
    10^50*e.t.a i - if i=k then 10^61 else 0

def quad (a b : Aff) (w : W) := lin a.a w * lin b.a w

def stepAt (e : Eqn) (k : Idx) (w : W) : ℝ :=
  -(constant e + lin (discrepancy e k) w + quad e.p.1 e.q.1 w +
    quad e.p.2.1 e.q.2.1 w + quad e.p.2.2 e.q.2.2 w) / 10^61

def step (r : Idx → Eqn) (w : W) (k : Idx) := stepAt (r k) k w

abbrev Small (a : Aff) := ∀ i, |a.a i| ≤ 10^13
abbrev Tiny (p : Triple) := Small p.1 ∧ Small p.2.1 ∧ Small p.2.2
abbrev Valid (e : Eqn) (k : Idx) :=
  Tiny e.p ∧ Tiny e.q ∧ |constant e| ≤ 10^54 ∧ ∀ i, |discrepancy e k i| ≤ 10^54

theorem mixed_sum (a b : Aff) (w : W) :
    lin (mixed a b) w = a.b*lin b.a w + b.b*lin a.a w := by
  simp only [lin,mixed,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,
    ← mul_sum]

theorem discrepancy_sum (e : Eqn) (k : Idx) (w : W) :
    lin (discrepancy e k) w =
      lin (mixed e.p.1 e.q.1) w + lin (mixed e.p.2.1 e.q.2.1) w +
      lin (mixed e.p.2.2 e.q.2.2) w - 10^50*lin e.t.a w - 10^61*w k := by
  simp only [lin,discrepancy,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_ite,Int.cast_zero,sub_mul,add_mul,ite_mul,zero_mul,
    sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum,sum_ite_eq',mem_univ,if_true]

theorem solved_at (e : Eqn) (k : Idx) (w : W) (h : stepAt e k w = w k) :
    inner3 (vec e.p w) (vec e.q w) = val e.t w := by
  unfold stepAt at h
  rw [discrepancy_sum, mixed_sum, mixed_sum, mixed_sum] at h
  simp only [constant,quad,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat] at h
  simp only [inner3,vec,val]
  linarith only [h]

theorem lin_sub (a : Coeff) (x y : W) : lin a x - lin a y = lin a (x-y) := by
  simp only [lin,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem lin_est (a : Coeff) (w : W) {B : ℤ} (h : ∀ i, |a i| ≤ B) :
    |lin a w| ≤ 55*(B:ℝ)*‖w‖ := by
  have hB : 0 ≤ (B:ℝ) := by exact_mod_cast (abs_nonneg _).trans (h 0)
  calc
    _ ≤ ∑ i, |(a i:ℝ)*w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Idx, (B:ℝ)*‖w‖ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      have hh : |(a i:ℝ)| ≤ (B:ℝ) := by exact_mod_cast h i
      exact mul_le_mul hh (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i)
        (abs_nonneg _) hB
    _ = _ := by simp [Idx,mul_assoc]

theorem small_lin {a : Aff} (h : Small a) (w : W) :
    |lin a.a w| ≤ 55*10^13*‖w‖ := by
  simpa only [Int.cast_pow,Int.cast_ofNat] using lin_est a.a w h

theorem quad_diff {a b : Aff} (ha : Small a) (hb : Small b) {x y : W}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |quad a b x - quad a b y| ≤ 2*(55*10^13)^2*‖x-y‖ := by
  have he : quad a b x - quad a b y =
      lin a.a x * lin b.a (x-y) + lin b.a y * lin a.a (x-y) := by
    rw [← lin_sub, ← lin_sub]
    unfold quad; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h1 : |lin a.a x| ≤ 55*10^13 := by linarith [small_lin ha x]
  have h2 : |lin b.a y| ≤ 55*10^13 := by linarith [small_lin hb y]
  linarith only [mul_le_mul h1 (small_lin hb (x-y)) (abs_nonneg _) (by norm_num),
    mul_le_mul h2 (small_lin ha (x-y)) (abs_nonneg _) (by norm_num)]

theorem step_diff {e : Eqn} {k : Idx} (h : Valid e k) {x y : W}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |stepAt e k x - stepAt e k y| ≤ (1/2)*‖x-y‖ := by
  obtain ⟨⟨a,b,c⟩,⟨d,f,g⟩,_,herr⟩ := h
  have h0 : |lin (discrepancy e k) x - lin (discrepancy e k) y| ≤
      55*10^54*‖x-y‖ := by
    rw [lin_sub]
    simpa only [Int.cast_pow,Int.cast_ofNat] using lin_est _ (x-y) herr
  have h1 := quad_diff a d hx hy
  have h2 := quad_diff b f hx hy
  have h3 := quad_diff c g hx hy
  rw [abs_le] at h0 h1 h2 h3
  rw [abs_le]; unfold stepAt
  constructor <;> linarith only [h0,h1,h2,h3,norm_nonneg (x-y)]

theorem step_zero {e : Eqn} {k : Idx} (h : Valid e k) : |stepAt e k 0| ≤ 1/2 := by
  have he : |(constant e:ℝ)| ≤ 10^54 := by exact_mod_cast h.2.2.1
  simp only [stepAt,quad,lin,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
  rw [abs_le] at he ⊢
  constructor <;> linarith

theorem box_solution (r : Idx → Eqn) (ok : ∀ i, Valid (r i) i) :
    ∃ w : W, ‖w‖ ≤ 1 ∧ ∀ i, inner3 (vec (r i).p w) (vec (r i).q w) = val (r i).t w := by
  let s := closedBall (0:W) 1
  have mem (x : W) : x ∈ s ↔ ‖x‖ ≤ 1 := by simp [s,mem_closedBall]
  have lip (x y : W) (hx : x ∈ s) (hy : y ∈ s) :
      ‖step r x - step r y‖ ≤ (1/2)*‖x-y‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact step_diff (ok i) ((mem x).mp hx) ((mem y).mp hy)
  have hz : (0:W) ∈ s := by simp [mem]
  have h0 : ‖step r 0‖ ≤ 1/2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact step_zero (ok i)
  have maps : Set.MapsTo (step r) s s := by
    intro x hx
    apply (mem _).mpr
    have h := lip x 0 hx hz
    rw [sub_zero] at h
    linarith only [h,h0,(mem x).mp hx,norm_sub_norm_le (step r x) (step r 0)]
  have ctr : ContractingWith (1/2) (maps.restrict (step r) s s) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (step r x.val) (step r y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    simpa using lip x.val y.val x.property y.property
  obtain ⟨w,hw,hfix,_⟩ := ContractingWith.exists_fixedPoint' (s:=s) (f:=step r)
    isClosed_closedBall.isComplete maps ctr hz (edist_ne_top (0:W) (step r 0))
  exact ⟨w,(mem _).mp hw,fun i => solved_at _ _ w (congrFun hfix.eq i)⟩

end Tammes23.Example
