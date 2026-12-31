import RigidLevel

/-! # Small rotations, including the antipodal case

At a maximum all sufficiently short contact-preserving motions must
fail to improve the chosen dot product. The quadratic numerator of the
rational rotation handles a vanishing first derivative explicitly.
-/

noncomputable section
namespace Tammes23.Example
open Set Filter
open scoped Topology
set_option maxHeartbeats 2200000

theorem cap_lt : cap < 1 := by norm_num [cap]

theorem spin_zero (u x : V) : spin u 0 x = x := by simp [spin,den]

theorem spin_fix (u : V) (hu : sq3 u = 1) (t : ℝ) : spin u t u = u := by
  have h : turn u u = 0 := by ext <;> simp [turn,mul_comm]
  have hn : 1+t^2 ≠ 0 := by positivity
  have hdot : inner3 u u = 1 := hu
  simp only [spin,den,h,hu,hdot,smul_zero,sub_zero,mul_one,← add_smul,smul_smul]
  rw [show (1+t^2)⁻¹*(1-t^2+2*t^2) = 1 by field_simp; ring,one_smul]

theorem spin_cont (u y : V) : Continuous fun t : ℝ => spin u t y := by
  have hd : Continuous (den u) :=
    continuous_const.add ((continuous_id.pow 2).mul continuous_const)
  have hi := hd.inv₀ (fun t => (positive_den u t).ne')
  exact hi.smul ((((continuous_const.sub ((continuous_id.pow 2).mul continuous_const)).smul
    continuous_const).sub ((continuous_const.mul continuous_id).smul continuous_const)).add
    (((continuous_const.mul (continuous_id.pow 2)).mul continuous_const).smul continuous_const))

theorem triple (x y z : V) : inner3 (turn x y) z = inner3 x (turn y z) := by
  simp only [turn,inner3];ring

theorem gram_three (u x y : V) :
    (inner3 (turn u x) y)^2 =
      sq3 u * sq3 x * sq3 y + 2*inner3 u x*inner3 u y*inner3 x y -
        sq3 u*inner3 x y^2-sq3 x*inner3 u y^2-sq3 y*inner3 u x^2 := by
  simp only [sq3,turn,inner3]
  ring

def Improves (u x y : V) := ∀ᶠ t in 𝓝 (0:ℝ),
  0 < t → inner3 x y < inner3 x (spin u t y)

theorem spin_better {u x y : V} (h : 0 < inner3 (turn u x) y ∨
    (0 ≤ inner3 (turn u x) y ∧ transverse u x y < 0)) : Improves u x y := by
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → t*transverse u x y < inner3 (turn u x) y := by
    rcases h with h|h
    · have ht : Continuous (fun t : ℝ => t*transverse u x y) :=
        continuous_id.mul continuous_const
      have ht' : (0:ℝ)*transverse u x y < inner3 (turn u x) y := by simpa using h
      exact (ht.continuousAt.eventually (gt_mem_nhds ht')).mono (fun _ he _ => he)
    · exact Eventually.of_forall (fun _ he => (mul_neg_of_pos_of_neg he h.2).trans_le h.1)
  apply h1.mono
  intro t ht hp
  have he := spin_change u t x y
  have neg : chord x (spin u t y) - chord x y < 0 := by
    apply neg_of_mul_neg_right _ (positive_den u t).le
    linarith only [he,mul_lt_mul_of_pos_left (ht hp) hp]
  have id (a b : V) : chord a b = inner3 a a + inner3 b b - 2*inner3 a b := by
    unfold chord inner3; ring
  rw [id,id,spin_dot] at neg
  linarith

theorem spin_either (u x y : V) (h : inner3 (turn u x) y ≠ 0 ∨ transverse u x y < 0) :
    ∃ v : V, (v=u ∨ v= -u) ∧ Improves v x y := by
  have dn : inner3 (turn (-u) x) y = -inner3 (turn u x) y := by
    simp only [inner3,turn,Prod.fst_neg,Prod.snd_neg];ring
  rcases lt_trichotomy (inner3 (turn u x) y) 0 with hn|hz|hp
  · exact ⟨-u,Or.inr rfl,spin_better (Or.inl (by rw [dn];linarith))⟩
  · exact ⟨u,Or.inl rfl,spin_better (Or.inr ⟨hz.ge,h.resolve_left (not_not.mpr hz)⟩)⟩
  · exact ⟨u,Or.inl rfl,spin_better (Or.inl hp)⟩

theorem rotate_closer {x y : V} (hx : sq3 x = 1) (hy : sq3 y = 1)
    (h : inner3 x y < 1) : ∃ u : V, Improves u x y := by
  rcases lt_or_ge (-1) (inner3 x y) with ha|ha
  · refine ⟨turn x y,spin_better (Or.inl ?_)⟩
    rw [triple,cross_pair,hx,show inner3 y y = 1 from hy]
    nlinarith
  · have neg : ∃ u, transverse u x y < 0 := by
      by_contra! hn
      have h1 := hn (1,0,0)
      have h2 := hn (0,1,0)
      have h3 := hn (0,0,1)
      norm_num [transverse,sq3,inner3] at h1 h2 h3 ha
      linarith
    obtain ⟨u,hu⟩ := neg
    obtain ⟨v,_,hv⟩ := spin_either u x y (Or.inr hu)
    exact ⟨v,hv⟩

theorem circle_closer {p x y : V} (hp : sq3 p = 1) (hx : sq3 x = 1)
    (hy : sq3 y = 1) (h1 : inner3 p x = cap) (h2 : inner3 p y = cap)
    (h : inner3 x y < 1) : ∃ u, (∀ t, spin u t p = p) ∧ Improves u x y := by
  have hand : inner3 (turn p x) y ≠ 0 ∨ transverse p x y < 0 := by
    by_cases g : inner3 (turn p x) y = 0
    · right
      have hh := gram_three p x y
      rw [g,hp,hx,hy,h1,h2] at hh
      have prod : (1-inner3 x y)*(1+inner3 x y-2*cap^2) = 0 := by linarith
      have he := (mul_eq_zero.mp prod).resolve_left (by linarith)
      unfold transverse
      rw [hp,h1,h2]
      linarith
    · exact Or.inl g
  obtain ⟨u,hu,hv⟩ := spin_either p x y hand
  refine ⟨u,?_,hv⟩
  intro t
  rcases hu with rfl|rfl
  · exact spin_fix _ hp _
  · have hneg : sq3 (-p) = 1 := by simpa [sq3,inner3] using hp
    have hn := spin_fix (-p) hneg t
    have he : spin (-p) t (-p) = -spin (-p) t p := by
      simpa using spin_mul (-p) p t (-1)
    rw [he] at hn
    exact neg_injective hn

theorem no_gain {G : Network} {S : Set Packing} (l : Level G S)
    {w : Packing} (hw : w ∈ S) {a b : Label}
    (high : ∀ z ∈ S, inner3 (z a) (z b) ≤ inner3 (w a) (w b))
    (f : ℝ → Packing) (h0 : f 0 = w) (hc : Regular f)
    (ok : ∀ᶠ t in 𝓝 (0:ℝ), spherical (f t) ∧ locked G (f t))
    (gain : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → inner3 (w a) (w b) < inner3 (f t a) (f t b)) :
    False := by
  obtain ⟨r,s,hrs,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((l.stable w hw f h0 hc ok).and gain)
  obtain ⟨t,ht,ht'⟩ := exists_between hrs.2
  have h := hsub (show t ∈ Ioo r s from ⟨hrs.1.trans ht,ht'⟩)
  exact (not_lt.mpr (high (f t) h.1)) (h.2 ht)

end Tammes23.Example
