import GridRim
import Barrier

/-!
# From the four integer corner tests to the isolation radius

No original cell index is used here. The matching may omit one polygon;
only targets corresponding to actual core directions are counted.
-/

noncomputable section
namespace Tammes23.Mesh
open Grid Finset

theorem farther_end {x l u : ℝ} (a : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    (x-a)^2 ≤ (l-a)^2 ∨ (x-a)^2 ≤ (u-a)^2 := by
  rcases le_total x a with h | h
  · left; nlinarith
  · right; nlinarith

theorem corners_close {p a l u : P} {r : ℝ} (box : InBox l u p)
    (h₀ : dsq a l ≤ r) (h₁ : dsq a (l.1,u.2) ≤ r)
    (h₂ : dsq a (u.1,l.2) ≤ r) (h₃ : dsq a u ≤ r) :
    dsq p a ≤ r := by
  obtain ⟨hl,hu,hb,ht⟩ := box
  simp only [dsq] at *
  rcases farther_end a.1 hl hu with h | h <;>
    rcases farther_end a.2 hb ht with k | k <;> linarith

theorem grid_corner {a b : Pt} (h : dist2 a b ≤ 3600^2) :
    dsq (liftPt M a) (liftPt M b) ≤ (3600/(M:ℝ))^2 := by
  have hm := mr_pos
  have hh : (dist2 a b : ℝ) ≤ 3600^2 := by exact_mod_cast h
  rw [dist_scale m_pos] at hh
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith

theorem target_round {a : Pt} {t : P} (hx : |(M:ℝ)*t.1-a.1| ≤ 1/2)
    (hy : |(M:ℝ)*t.2-a.2| ≤ 1/2) :
    dsq (liftPt M a) t ≤ (1/(M:ℝ))^2 := by
  have hm := mr_pos
  have hxx : ((M:ℝ)*t.1-a.1)^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hyy : ((M:ℝ)*t.2-a.2)^2 ≤ (1/2:ℝ)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy _
  simp only [dsq,liftPt]
  field_simp
  linarith

theorem enlarged_distance {p a t : P} {b : ℝ}
    (hp : dsq p a ≤ (3600*b)^2) (ht : dsq a t ≤ b^2) :
    dsq p t ≤ (3601*b)^2 := by
  unfold dsq at *
  linarith [sq_nonneg ((p.1-a.1)-3600*(a.1-t.1)),sq_nonneg ((p.2-a.2)-3600*(a.2-t.2))]

def tolerance : ℝ := 3601 / 2^28

theorem local_match {p t : P} {a l u : Pt} (box : InBox (liftPt M l) (liftPt M u) p)
    (h₀ : dist2 a l ≤ 3600^2) (h₁ : dist2 a (l.1,u.2) ≤ 3600^2)
    (h₂ : dist2 a (u.1,l.2) ≤ 3600^2) (h₃ : dist2 a u ≤ 3600^2)
    (hx : |(M:ℝ)*t.1-a.1| ≤ 1/2) (hy : |(M:ℝ)*t.2-a.2| ≤ 1/2) :
    chord (stereo p) (stereo t) ≤ 4*tolerance^2 := by
  have hk := corners_close box (grid_corner h₀) (grid_corner h₁)
    (grid_corner h₂) (grid_corner h₃)
  have h := enlarged_distance (a:=liftPt M a) (p:=p) (b:=1/(M:ℝ))
    (by simpa [div_eq_mul_inv] using hk) (target_round hx hy)
  have heq : 3601*(1/(M:ℝ)) = tolerance := by norm_num [M,tolerance]
  rw [heq] at h
  exact (chord_bound _ _).trans (by linarith)

theorem second_anchor {a b r s : ℝ}
    (hr : r^2=1-a^2) (hs : s^2=1-b^2)
    (hr' : 69/100 ≤ r) (hs' : 69/100 ≤ s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 723/1000) (hgap : b-a ≤ budget) :
    chord (r,0,a) (s,0,b) ≤ 4*budget^2 := by
  have eq : (r-s)*(r+s) = (b-a)*(a+b) := by nlinarith
  have hpos : 0 < r+s := by linarith
  have h₁ : 0 ≤ r-s := nonneg_of_mul_nonneg_left
    (eq.symm ▸ mul_nonneg (sub_nonneg.mpr hab) (by linarith) : 0 ≤ (r-s)*(r+s)) hpos
  have h₂ : r-s ≤ (3/2)*(b-a) := by
    apply le_of_mul_le_mul_right _ hpos
    rw [eq]
    linarith [mul_le_mul_of_nonneg_left (show a+b ≤ (3/2)*(r+s) by linarith)
      (sub_nonneg.mpr hab)]
  have h₃ := pow_le_pow_left₀ h₁ h₂ 2
  have h₄ := pow_le_pow_left₀ (sub_nonneg.mpr hab) hgap 2
  simp only [chord]
  nlinarith [sq_nonneg (b-a)]

theorem template_sum {ι : Type*} [Fintype ι] (n : Fintype.card ι ≤ 21)
    {d2 : ι → ℝ} (matchEach : ∀ i, d2 i ≤ 4*tolerance^2)
    {anchor D : ℝ} (hb : anchor ≤ 4*budget^2) (hD : D^2 ≤ (∑ i, d2 i) + anchor) :
    D < reach := by
  have total := sum_le_sum (s:=univ) fun i _ => matchEach i
  rw [sum_const,card_univ,nsmul_eq_mul] at total
  have hf : (Fintype.card ι : ℝ) ≤ 21 := by exact_mod_cast n
  have h := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ 4*tolerance^2)
  have goal : D^2 < reach^2 := by
    have bound : 4*21*tolerance^2+4*budget^2 < reach^2 := distance_from_template
    linarith
  have hp : 0 < reach := by norm_num [reach]
  nlinarith

end Tammes23.Mesh
