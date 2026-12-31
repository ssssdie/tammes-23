import GridRim

/-!
# Choosing the two circular marks and checking possible carriers

We work in the tangent frame of the first anchor, with the other anchor
in horizontal direction (1,0). The three neighbor directions have been
ordered by their pairwise inner products. The argument uses no inverse
trigonometric functions or generic-position assumption.
-/

noncomputable section
namespace Tammes23.Mesh
open Grid

def radius : ℝ := Real.sqrt ((1+cPlus)/(1-cPlus))
def arcA : ℤ := 334636595
def arcB : ℤ := 568882211

theorem radius_pos : 0 < radius :=
  Real.sqrt_pos_of_pos (by norm_num [cPlus])

theorem radius_sq : radius^2 = (1+cPlus)/(1-cPlus) :=
  Real.sq_sqrt (by norm_num [cPlus])

theorem sigma_sq : sigma^2 = 1-cPlus^2 :=
  Real.sq_sqrt (by norm_num [cPlus])

theorem anchor_ratio : sigma/(1-cPlus) = radius := by
  have h : 0 < 1-cPlus := sub_pos.mpr threshold_lt
  have hpos := div_pos sigma_pos h
  have heq : (sigma/(1-cPlus))^2 = radius^2 := by
    rw [div_pow,sigma_sq,radius_sq]
    field_simp
    ring
  nlinarith [radius_pos]

theorem dot_upper {x r : ℝ}
    (h : inner3 (sigma,0,cPlus) (sigma*x,sigma*r,cPlus) ≤ cPlus) :
    x ≤ 42/100 := by
  have he : sigma^2*x+cPlus^2 ≤ cPlus := by
    simp only [inner3] at h; linarith
  rw [sigma_sq] at he
  unfold cPlus at he
  linarith

/-- x ≥ y ≥ z are the three pairwise inner products. -/
theorem ordered_marks {x r y s : ℝ} (hv : x^2+r^2=1) (hw : y^2+s^2=1)
    (h1 : y ≤ x) (h2 : x*y+r*s ≤ y) (h3 : x ≤ 42/100) :
    -(1/2) ≤ x ∧ -(17/20) < y ∧ ((0 ≤ r ∧ s ≤ 0) ∨ (r ≤ 0 ∧ 0 ≤ s)) := by
  have hx : -(1/2) ≤ x := by
    linarith [sq_nonneg (1+x+y),sq_nonneg (r+s)]
  have hy : -(17/20) < y := by
    have he : (y+(x*y+r*s))^2+((1+x)*s-r*y)^2 = 2+2*x := by
      calc
        _ = ((1+x)^2+r^2)*(y^2+s^2) := by ring
        _ = _ := by rw [hw]; linarith
    by_contra! hn
    have hm : y+(x*y+r*s) ≤ -(17/10) := by linarith
    have hq : (17/10:ℝ)^2 ≤ (y+(x*y+r*s))^2 := by nlinarith
    linarith [sq_nonneg ((1+x)*s-r*y)]
  refine ⟨hx,hy,?_⟩
  have hprod : r*s ≤ 0 := by
    rcases le_or_gt y 0 with h | h
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x-1 ≤ 0 by linarith) h]
    have hr : 4/5 ≤ r^2 := by nlinarith
    have hs : 4/5 ≤ s^2 := by nlinarith
    have hh := mul_le_mul hr hs (by norm_num : (0:ℝ) ≤ 4/5) (sq_nonneg _)
    by_contra! hp
    have hu : r*s ≤ 42/100 := by nlinarith [mul_nonneg (h.le.trans h1) h.le]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hu)]
  rcases mul_nonpos_iff.mp hprod with h | h
  · exact Or.inl h
  · exact Or.inr h

def ArcMark (p : P) (a : ℝ) : Prop := rad p = radius^2 ∧ -a*radius ≤ p.1

theorem projected_mark {x r a : ℝ} (hu : x^2+r^2=1) (hx : -a ≤ x) :
    ArcMark (project (sigma*x,sigma*r,cPlus)) a ∧
    (project (sigma*x,sigma*r,cPlus)).2 = radius*r := by
  have he : project (sigma*x,sigma*r,cPlus) = (radius*x,radius*r) := by
    rw [← anchor_ratio]
    simp only [project]
    apply Prod.ext <;> dsimp <;> ring
  rw [he]
  refine ⟨⟨?_,?_⟩,rfl⟩
  · simp only [rad]
    rw [mul_pow,mul_pow,← mul_add,hu,mul_one]
  · dsimp; linarith [mul_le_mul_of_nonneg_right hx radius_pos.le]

theorem radius_lo : (R2:ℝ) < (M:ℝ)^2 * radius^2 := by
  rw [radius_sq]; norm_num [M,R2,cPlus]

theorem arc_thresholds : (1/2)*radius*(M:ℝ) < (arcA:ℝ)+1 ∧
    (17/20)*radius*(M:ℝ) < (arcB:ℝ)+1 := by
  have he := radius_sq
  unfold cPlus at he
  norm_num [M,arcA,arcB]
  constructor <;> nlinarith

theorem wall_lo : ((W / (S/M) : ℤ):ℝ)/M < cPlus/sigma := by
  have he : W / (S/M) = 280803873 := by decide +kernel
  rw [he,div_lt_div_iff₀ mr_pos sigma_pos]
  have hh := sigma_sq
  unfold cPlus at hh ⊢
  norm_num [M]
  nlinarith [sigma_pos]

variable {ι : Type*} [Fintype ι]

theorem radius_carrier {p : P} {w : ι → ℝ} {v : ι → Pt}
    (h : Mean w (fun i => liftPt M (v i)) p) (hc : rad p = radius^2) :
    ∃ i, R2 ≤ (v i).1^2+(v i).2^2 := by
  by_contra! hbad
  have hm := mr_pos
  have bound (i : ι) : ell (liftPt M (v i)) ≤ 1+(R2:ℝ)/(M:ℝ)^2 := by
    have hy : (energy M (v i) : ℝ) ≤ (M:ℝ)^2+R2 := by
      have : energy M (v i) ≤ M^2 + R2 := by unfold energy; linarith [hbad i]
      exact_mod_cast this
    rw [energy_scale m_pos] at hy
    have hh : ell (liftPt M (v i))-1 ≤ (R2:ℝ)/(M:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have ht := avg_le h.pos bound
  rw [avg_const h.total,mean_ell h] at ht
  have hr : (R2:ℝ)/(M:ℝ)^2 < radius^2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [radius_lo]
  unfold ell at ht
  linarith [variance_nonneg h]

theorem wall_carrier {p : P} {l u : Pt} (inside : InBox (liftPt M l) (liftPt M u) p)
    (h : p.1 = cPlus/sigma) : W / (S/M) ≤ u.1 := by
  have hw := (wall_lo.trans_le (h ▸ inside.2.1 : cPlus/sigma ≤ (liftPt M u).1)).le
  have he := (div_le_div_iff_of_pos_right mr_pos).mp hw
  exact_mod_cast he

theorem arc_carrier {p : P} {l u : Pt} {a : ℝ} {k : ℤ}
    (inside : InBox (liftPt M l) (liftPt M u) p) (h : ArcMark p a)
    (floor : a*radius*(M:ℝ) < (k:ℝ)+1) :
    -k-1 ≤ u.1 ∧ (0 ≤ p.2 → 0 ≤ u.2) ∧ (p.2 ≤ 0 → l.2 ≤ 0) := by
  obtain ⟨_,hx,hy,hz⟩ := inside
  simp only [liftPt] at hx hy hz
  rw [le_div_iff₀ mr_pos] at hx hz
  rw [div_le_iff₀ mr_pos] at hy
  refine ⟨?_,?_,?_⟩
  · have he : -(k:ℝ)-1 ≤ u.1 := by
      linarith [mul_le_mul_of_nonneg_right h.2 mr_pos.le]
    exact_mod_cast he
  · intro hr
    exact_mod_cast le_trans (mul_nonneg hr mr_pos.le) hz
  · intro hr
    exact_mod_cast le_trans hy (mul_nonpos_of_nonpos_of_nonneg hr mr_pos.le)

end Tammes23.Mesh
