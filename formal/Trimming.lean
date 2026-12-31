import Exclusion
import Mathlib.Data.Finset.Max

/-!
# Cutting a polygon without missing a sublevel point

An oriented output half-plane is tested on the retained vertices and the
exact edge zeros only. For a segment the edge lemma suffices. In dimension
two we use the input side inequalities, their boundary segments and the
absence of a nonzero recession direction. A line parallel to the output
half-plane cuts a chord whose endpoints are covered by the edge lemma.
-/

noncomputable section
open Finset
namespace Tammes23

def interp (t a b : ℝ) := (1-t)*a + t*b

def along (p q : P) (t : ℝ) : P := (interp t p.1 q.1, interp t p.2 q.2)

def ray (p d : P) (t : ℝ) : P := (p.1+t*d.1, p.2+t*d.2)

def level (a : P) (b : ℝ) (p : P) := form a p + b

def ConcaveScore (g : P → ℝ) : Prop :=
  ∀ p q t, 0 ≤ t → t ≤ 1 → interp t (g p) (g q) ≤ g (along p q t)

theorem along_level (a : P) (b : ℝ) (p q : P) (t : ℝ) :
    level a b (along p q t) = interp t (level a b p) (level a b q) := by
  unfold level form along interp
  dsimp
  ring

theorem ray_level (a : P) (b : ℝ) (p d : P) (t : ℝ) :
    level a b (ray p d t) = level a b p + t * form a d := by
  unfold level form ray
  dsimp
  ring

theorem affine_concave (a : P) (b : ℝ) : ConcaveScore (level a b) := by
  intro p q t _ _
  exact (along_level a b p q t).ge

theorem pair_concave {k : ℝ} {y : P} (h : k*ell y ≤ 1) :
    ConcaveScore (fun x => score k x y) := by
  intro p q t ht hu
  have pos := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (mul_nonneg (sub_nonneg.mpr h) (sqdist_nonneg p q))
  have eq : score k (along p q t) y - interp t (score k p y) (score k q y) =
      t*(1-t)*((1-k*ell y)*dsq p q) := by
    simp only [score, along, ell, rad, dsq, interp]
    ring
  linarith

/-- Scalar tests made by the checker on one edge. The last two tests are
the output half-plane evaluated at a zero, with the denominator cleared. -/
structure EdgeTest (u v a b : ℝ) : Prop where
  left : u ≤ 0 → 0 ≤ a
  right : v ≤ 0 → 0 ≤ b
  cutAB : u ≤ 0 → 0 < v → 0 ≤ v*a - u*b
  cutBA : v ≤ 0 → 0 < u → 0 ≤ u*b - v*a

theorem edge_cross {u v a b t : ℝ} (hu : u ≤ 0) (hv : 0 < v)
    (ha : 0 ≤ a) (hz : 0 ≤ v*a - u*b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : interp t u v ≤ 0) : 0 ≤ interp t a b := by
  rcases le_total 0 b with hb | hb
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha) (mul_nonneg ht hb)
  have h := mul_nonneg_of_nonpos_of_nonpos hs (show b-a ≤ 0 by linarith)
  have ident : (v-u)*interp t a b = v*a-u*b + interp t u v*(b-a) := by unfold interp; ring
  exact nonneg_of_mul_nonneg_right (ident.symm ▸ add_nonneg hz h : 0 ≤ (v-u)*interp t a b)
    (by linarith : 0 < v-u)

theorem edge_safe {u v a b t : ℝ} (h : EdgeTest u v a b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : interp t u v ≤ 0) : 0 ≤ interp t a b := by
  rcases le_or_gt u 0 with hu | hu <;> rcases le_or_gt v 0 with hv | hv
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (h.left hu))
      (mul_nonneg ht (h.right hv))
  · exact edge_cross hu hv (h.left hu) (h.cutAB hu hv) ht ht' hs
  · have swap (x y : ℝ) : interp t x y = interp (1-t) y x := by unfold interp; ring
    rw [swap] at hs ⊢
    exact edge_cross hv hu (h.right hv) (h.cutBA hv hu) (by linarith) (by linarith) hs
  · have hpos : 0 < interp t u v := by
      rcases eq_or_lt_of_le ht with heq | hlt
      · subst t; simpa [interp]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hu.le) (mul_pos hlt hv)
    linarith

theorem edge_lemma {u v b t : ℝ} {p q a : P} {g : P → ℝ}
    (hg : ConcaveScore g) (h₁ : u ≤ g p) (h₂ : v ≤ g q)
    (h : EdgeTest u v (level a b p) (level a b q)) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : g (along p q t) ≤ 0) : 0 ≤ level a b (along p q t) := by
  rw [along_level]
  apply edge_safe h ht ht'
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left h₂ ht)).trans ((hg p q t ht ht').trans hs)

variable {ι : Type*} [Fintype ι]

theorem first_hit (z a : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (ha : ∃ i, a i < 0) :
    ∃ t, 0 ≤ t ∧ (∀ i, 0 ≤ z i + t*a i) ∧ ∃ i, z i + t*a i = 0 := by
  classical
  let S := univ.filter (fun i => a i < 0)
  have sn : S.Nonempty := by
    obtain ⟨i,hi⟩ := ha
    exact ⟨i, mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image S (fun j => z j / (-a j)) sn
  have hneg : 0 < -a i := neg_pos.mpr (mem_filter.mp hi).2
  let t := z i / (-a i)
  have ht : 0 ≤ t := div_nonneg (hz i) hneg.le
  refine ⟨t, ht, ?_, i, ?_⟩
  · intro j
    rcases le_or_gt 0 (a j) with hj | hj
    · exact add_nonneg (hz _) (mul_nonneg ht hj)
    have hle : t ≤ z j / (-a j) := hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    linarith [(le_div_iff₀ (neg_pos.mpr hj)).mp hle]
  · have h : t * (-a i) = z i := div_mul_cancel₀ _ hneg.ne'
    linarith

theorem orth_dir (a : P) : ∃ d : P, d ≠ (0,0) ∧ form a d = 0 := by
  by_cases h : a = (0,0)
  · subst a; exact ⟨(1,0), by simp, by simp [form]⟩
  refine ⟨(-a.2,a.1), ?_, by simp [form]; ring⟩
  intro he
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  simp only [neg_eq_zero] at ha
  exact h (Prod.ext hb ha)

/-- Reach a boundary edge on a prescribed ray of a bounded polygon. -/
theorem end_ray {n : ι → P} {c : ι → ℝ} {p d : P}
    (hp : ∀ i, 0 ≤ level (n i) (c i) p) (h : ∃ i, form (n i) d < 0) :
    ∃ t, 0 ≤ t ∧ (∀ i, 0 ≤ level (n i) (c i) (ray p d t)) ∧
      ∃ i, level (n i) (c i) (ray p d t) = 0 := by
  simp only [ray_level]
  exact first_hit _ _ hp h

theorem chord_end {p d : P} {t u : ℝ} {g : P → ℝ} (hg : ConcaveScore g)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : g p ≤ 0) :
    g (ray p d t) ≤ 0 ∨ g (ray p (-d.1,-d.2) u) ≤ 0 := by
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · subst t; left; simpa [ray]
  have h : 0 < t+u := by linarith
  have hp : 0 < t/(t+u) := div_pos ht0 h
  have hq : t/(t+u) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have back : along (ray p d t) (ray p (-d.1,-d.2) u) (t/(t+u)) = p := by
    apply Prod.ext <;> simp only [along, ray, interp] <;> field_simp <;> ring
  have hj := hg (ray p d t) (ray p (-d.1,-d.2) u) _ hp.le hq
  rw [back] at hj
  by_contra! hn
  have hpos : 0 < interp (t/(t+u)) (g (ray p d t)) (g (ray p (-d.1,-d.2) u)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hq) hn.1.le) (mul_pos hp hn.2)
  linarith

/-- Test any supporting half-plane of the proposed output. Each input
side that is tight in the polygon is covered by its stated segment. -/
theorem trim_support {n p q : ι → P} {c f r : ι → ℝ} {g : P → ℝ}
    (hg : ConcaveScore g)
    (bounded : ∀ d : P, d ≠ (0,0) → ∃ i, form (n i) d < 0)
    (side : ∀ x : P, (∀ i, 0 ≤ level (n i) (c i) x) → ∀ i, level (n i) (c i) x = 0 →
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = along (p i) (q i) t)
    (left : ∀ i, f i ≤ g (p i)) (right : ∀ i, r i ≤ g (q i))
    {a s : P} {b : ℝ}
    (tests : ∀ i, EdgeTest (f i) (r i) (level a b (p i)) (level a b (q i)))
    (inside : ∀ i, 0 ≤ level (n i) (c i) s) (feasible : g s ≤ 0) :
    0 ≤ level a b s := by
  obtain ⟨d,hd,perp⟩ := orth_dir a
  let e : P := (-d.1,-d.2)
  have he : e ≠ (0,0) := by simpa [e, Prod.ext_iff] using hd
  have opp : form a e = 0 := by unfold form e at *; dsimp; linarith
  obtain ⟨t,ht,htp,i,hi⟩ := end_ray inside (bounded d hd)
  obtain ⟨u,hu,hup,j,hj⟩ := end_ray inside (bounded e he)
  have atEnd (x : P) (hx : ∀ i, 0 ≤ level (n i) (c i) x) (k : ι)
      (hk : level (n k) (c k) x = 0) (hle : g x ≤ 0) : 0 ≤ level a b x := by
    obtain ⟨z,hz,hz',rfl⟩ := side x hx k hk
    exact edge_lemma hg (left k) (right k) (tests k) hz hz' hle
  rcases chord_end (d:=d) hg ht hu feasible with h | h
  · simpa only [ray_level, perp, mul_zero, add_zero] using atEnd _ htp i hi h
  · simpa only [ray_level, opp, mul_zero, add_zero] using atEnd _ hup j hj h

end Tammes23
