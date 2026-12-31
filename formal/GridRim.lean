import Chains
import Rounding

/-!
# The rational threshold, integer mesh coordinates and exterior edges

All comparisons used to enclose the disk and the wall are strict. The
angular parameter is the rational upper threshold, not the unknown root.
-/

noncomputable section
namespace Tammes23.Mesh
open Grid

def cPlus : ℝ := 7228469849 / 10000000000
def sigma : ℝ := Real.sqrt (1-cPlus^2)
def Domain (p : P) : Prop := rad p ≤ (1+cPlus)/(1-cPlus) ∧ p.1 ≤ cPlus/sigma
def M : ℤ := 268435456
def S : ℤ := 70368744177664
def K : ℤ := 9751454808820
def R2 : ℤ := 447926603225296684
def W : ℤ := 73611050745541

theorem threshold_lt : cPlus < 1 := by norm_num [cPlus]
theorem sigma_pos : 0 < sigma := Real.sqrt_pos_of_pos (by norm_num [cPlus])
theorem m_pos : 0 < M := by decide
theorem s_pos : 0 < S := by decide
theorem mr_pos : (0:ℝ) < M := by exact_mod_cast m_pos
theorem sr_pos : (0:ℝ) < S := by exact_mod_cast s_pos
theorem k_lo : (K:ℝ)/S ≤ (1-cPlus)/2 := by norm_num [cPlus,K,S]
theorem radius_hi : (M:ℝ)^2*((1+cPlus)/(1-cPlus)) < (R2:ℝ)+1 := by
  norm_num [M,cPlus,R2]

theorem wall_hi : cPlus/sigma < ((W:ℝ)+1)/S := by
  have hs := sigma_pos
  have hh : sigma^2 = 1-cPlus^2 := Real.sq_sqrt (by norm_num [cPlus])
  have sq : (cPlus*(S:ℝ))^2 < (((W:ℝ)+1)*sigma)^2 := by
    rw [mul_pow ((W:ℝ)+1), hh]
    norm_num [W,S,cPlus]
  rw [div_lt_div_iff₀ hs sr_pos]
  have pos : 0 < ((W:ℝ)+1)*sigma := mul_pos (by norm_num [W]) hs
  nlinarith

theorem project_domain (y : V) (hu : inner3 y y = 1)
    (hn : inner3 (0,0,1) y ≤ cPlus) (he : inner3 (sigma,0,cPlus) y ≤ cPlus) :
    Domain (project y) ∧ stereo (project y) = y := by
  have hz : y.2.2 < 1 := by
    have ht := threshold_lt
    simp [inner3] at hn; linarith
  have eq := stereo_project y hu hz
  exact ⟨⟨(disk_test _ threshold_lt).mp (by rwa [eq]),
    (wall_test _ sigma_pos).mp (by rwa [eq])⟩, eq⟩

def dt (a b : Pt) : ℤ := a.1*b.2-a.2*b.1
def scaled (p : P) : P := ((M:ℝ)*p.1,(M:ℝ)*p.2)
def raw (a : Pt) : P := ((a.1:ℝ),(a.2:ℝ))
def loc (v : ℕ → Pt) (i : ℕ) : P := liftPt M (v i)

abbrev RimTest (a b : Pt) : Prop :=
  (a.1 = b.1 ∧ a.2 < b.2 ∧ (W+1)*M < a.1*S) ∨
  (0 < dt a b ∧ (R2+1)*dist2 a b < dt a b ^ 2)

theorem det_eq (a b : Pt) : (dt a b : ℝ) = det (raw a) (raw b) := by
  simp [dt,raw,det]

theorem face_mul (p : P) (a b : Pt) :
    (M:ℝ)^2*face p (liftPt M a) (liftPt M b) =
    face (scaled p) (raw a) (raw b) := by
  have hm := mr_pos
  simp only [face,diff,det,liftPt,scaled,raw]
  field_simp

theorem wall_left {p : P} {a b : Pt} (hp : Domain p)
    (h : a.1 = b.1 ∧ a.2 < b.2 ∧ (W+1)*M < a.1*S) :
    0 < face (scaled p) (raw a) (raw b) := by
  obtain ⟨hx,hy,hw⟩ := h
  have hw' : ((W:ℝ)+1)/S < (a.1:ℝ)/M := by
    rw [div_lt_div_iff₀ sr_pos mr_pos]
    exact_mod_cast hw
  have hab := (lt_div_iff₀ mr_pos).mp (hp.2.trans_lt (wall_hi.trans hw'))
  have hdy : (a.2:ℝ) < b.2 := by exact_mod_cast hy
  have pos := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hdy)
  simp only [face,scaled,raw,det,diff,← hx]
  linarith

theorem det_bound (p a b : P) :
    (det a b - face p a b)^2 ≤ rad p * dsq a b := by
  unfold face rad dsq
  simp only [diff,det]
  nlinarith only [sq_nonneg (p.1*(a.1-b.1)+p.2*(a.2-b.2))]

theorem round_left {p : P} {a b : Pt} (hp : Domain p)
    (h : 0 < dt a b ∧ (R2+1)*dist2 a b < dt a b ^ 2) :
    0 < face (scaled p) (raw a) (raw b) := by
  have hrad : rad (scaled p) ≤ (R2:ℝ)+1 := by
    have eq : rad (scaled p) = (M:ℝ)^2 * rad p := by
      simp only [rad,scaled]; ring
    rw [eq]
    exact le_trans (mul_le_mul_of_nonneg_left hp.1 (sq_nonneg _)) radius_hi.le
  have hh : ((R2:ℝ)+1) * (dist2 a b : ℝ) < (dt a b : ℝ)^2 := by
    exact_mod_cast h.2
  have ht : (0:ℝ) < dt a b := by exact_mod_cast h.1
  have eq : (dist2 a b : ℝ) = dsq (raw a) (raw b) := by
    simp [dist2,dsq,raw]
  rw [det_eq,eq] at hh
  rw [det_eq] at ht
  have hlt := lt_of_le_of_lt ((det_bound (scaled p) (raw a) (raw b)).trans
    (mul_le_mul_of_nonneg_right hrad (sqdist_nonneg _ _))) hh
  by_contra! hbad
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hbad]

theorem exterior_left {p : P} {a b : Pt} (hp : Domain p) (h : RimTest a b) :
    0 < face p (liftPt M a) (liftPt M b) := by
  have hx : 0 < face (scaled p) (raw a) (raw b) :=
    h.elim (wall_left hp) (round_left hp)
  rw [← face_mul] at hx
  exact pos_of_mul_pos_right hx (sq_nonneg _)

def orient (v : ℕ → Pt) (t : Tri) : ℤ :=
  dt (v t.1) (v t.2.1) + dt (v t.2.1) (v t.2.2) + dt (v t.2.2) (v t.1)

theorem turn_positive {v : ℕ → Pt} {t : Tri} (h : 0 < orient v t) :
    0 < turn (loc v) t := by
  have hm := mr_pos
  have eq : (M:ℝ)^2*turn (loc v) t = (orient v t : ℝ) := by
    simp only [turn,loc,liftPt,area,det,orient,dt]
    push_cast
    field_simp
  have hp : (0:ℝ) < orient v t := by exact_mod_cast h
  rw [← eq] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end Tammes23.Mesh
