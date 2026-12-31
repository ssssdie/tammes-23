import DualRows

/-! # The sparse force residual acts on real velocities

The three rotational columns are paired with all infinitesimal rotations.
We take the closest frame as an input; this is why the final statement
is formulated for tuples aligned relative to the indicated reference.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def flat (x : Site → V) (j : Col) := axis (x j.1) j.2
def turn (u x : V) : V :=
  (u.2.1*x.2.2-u.2.2*x.2.1,u.2.2*x.1-u.1*x.2.2,u.1*x.2.1-u.2.1*x.1)
def Aligned (x y : Site → V) := ∀ u : V, ∑ i, inner3 (turn u (x i)) (y i) = 0
def tangentPart (x y : Site → V) (i : Site) := proj (x i) (y i)
def variation (x v : Site → V) (e : Edge) :=
  inner3 (x (contact e).1) (v (contact e).2) + inner3 (x (contact e).2) (v (contact e).1)

theorem axes_dot (x y : V) :
    (∑ a : Axis, axis x a*axis y a) = inner3 x y := by
  rw [Fin.sum_univ_three]
  rfl

theorem flat_sq (v : Site → V) :
    ∑ j, flat v j ^ 2 = ∑ i, sq3 (v i) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by simpa only [flat,sq,sq3] using axes_dot (v i) (v i)

theorem projection_aligned {x y : Site → V} (h : Aligned x y) :
    Aligned x (tangentPart x y) := by
  intro u
  rw [← h u]
  apply sum_congr rfl
  intro i _
  simp only [tangentPart,turn,inner3,proj]
  ring

theorem dot_edge (x v : Site → V) (e : Edge) :
    ∑ j, edgeCoeff (flat x) e j * flat v j = variation x v e := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [edgeCoeff,flat,add_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,if_true,axes_dot]
  unfold variation
  exact add_comm _ _

theorem full_incidence {R : Type} [CommRing R] (p : ℕ → R) (x : Col → R) (j : Col) :
    (∑ e ∈ inc j.1, p e.val * edgeCoeff x e j) = ∑ e : Edge, p e.val * edgeCoeff x e j := by
  apply sum_subset (subset_univ _)
  intro e _ he
  have h := not_or.mp (mt (incidence_test j.1 e) he)
  simp only [edgeCoeff,if_neg h.1,if_neg h.2,add_zero,mul_zero]

theorem force_action (p : ℕ → ℝ) (x v : Site → V)
    (tangent : ∀ i, inner3 (x i) (v i) = 0) (gauge : Aligned x v) :
    (∑ j, force p (flat x) j * flat v j) = ∑ e, p e.val * variation x v e := by
  have R : ∑ j : Col, p (43+j.1.val)*flat x j*flat v j = 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro i _
    simp only [flat,mul_assoc,← mul_sum,axes_dot,tangent,mul_zero]
  have M : ∑ j, moment p (flat x) j*flat v j = 0 := by
    rw [Fintype.sum_prod_type,← gauge (p 65,p 66,p 67)]
    apply sum_congr rfl
    intro i _
    rw [Fin.sum_univ_three]
    rfl
  simp only [force,add_mul,sum_add_distrib,R,M,add_zero,full_incidence]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [mul_assoc,← mul_sum,dot_edge]

end Tammes23.Example
