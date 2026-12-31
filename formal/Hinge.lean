import ContactBend

/-! # Continuous choice of the intersection of two contact circles

All statements are local around a transverse intersection. In particular
the two possible signs are not interchanged during the motion.
-/

noncomputable section
namespace Tammes23.Example
open Filter
open scoped Topology
set_option maxHeartbeats 2500000

def altitude2 (g : ℝ) := (1-g)*(1+g-2*cap^2)
def midCoeff (g : ℝ) := cap/(1+g)
def sideCoeff (s g : ℝ) := s*Real.sqrt (altitude2 g)/(1-g^2)
def hinge (s : ℝ) (x z : V) : V :=
  midCoeff (inner3 x z) • (x+z) + sideCoeff s (inner3 x z) • turn x z

theorem bend_pos {x z : V} (h : Bends x z) :
    0 < 1+inner3 x z ∧ 0 < 1-inner3 x z^2 ∧ 0 < altitude2 (inner3 x z) := by
  obtain ⟨lo,hi⟩ := h
  have hp : 0 < 1+inner3 x z := by linarith [sq_nonneg cap]
  refine ⟨hp,?_,?_⟩
  · nlinarith [mul_pos hp (sub_pos.mpr hi)]
  · exact mul_pos (by linarith) (by linarith)

theorem hinge_left {x z : V} (s : ℝ) (h : Bends x z) (hx : sq3 x = 1) :
    inner3 x (hinge s x z) = cap := by
  have hn := (bend_pos h).1.ne'
  unfold sq3 at hx
  rw [hinge,dot_addR,dot_mulR,dot_addR,dot_mulR,skew_zero',hx]
  simp only [midCoeff,mul_zero,add_zero]
  field_simp

theorem hinge_right {x z : V} (s : ℝ) (h : Bends x z) (hz : sq3 z = 1) :
    inner3 (hinge s x z) z = cap := by
  have hn := (bend_pos h).1.ne'
  have orth : inner3 (turn x z) z = 0 := by simp only [turn,inner3];ring
  unfold sq3 at hz
  rw [hinge,dot_addL,dot_mulL,dot_addL,dot_mulL,orth,hz]
  simp only [midCoeff,mul_zero,add_zero]
  field_simp
  ring

theorem hinge_unit {x z : V} {s : ℝ} (hs : s^2 = 1) (h : Bends x z)
    (hx : sq3 x = 1) (hz : sq3 z = 1) : sq3 (hinge s x z) = 1 := by
  have hmid := (bend_pos h).1.ne'
  have hside := (bend_pos h).2.1.ne'
  have hh : sideCoeff s (inner3 x z)^2 * (1-inner3 x z^2) =
      altitude2 (inner3 x z)/(1-inner3 x z^2) := by
    rw [sideCoeff,div_pow,mul_pow,hs,Real.sq_sqrt (bend_pos h).2.2.le]
    field_simp
  have orth : inner3 (turn x z) z = 0 := by simp only [turn,inner3];ring
  have hx' : inner3 x x = 1 := hx
  have hz' : inner3 z z = 1 := hz
  have id : sq3 (hinge s x z) = midCoeff (inner3 x z)^2*(2+2*inner3 x z) +
      sideCoeff s (inner3 x z)^2*(1-inner3 x z^2) := by
    unfold sq3 hinge
    simp only [dot_addL,dot_addR,dot_mulL,dot_mulR,cross_pair,hx,hx',hz',orth,
      skew_zero,skew_zero',swap_pair z x,swap_pair z (turn x z)]
    ring
  rw [id,hh]
  unfold midCoeff altitude2
  field_simp
  ring

theorem hinge_original {x y z : V} (hx : sq3 x = 1) (hy : sq3 y = 1) (hz : sq3 z = 1)
    (hxy : inner3 x y = cap) (hyz : inner3 y z = cap) (h : Bends x z) :
    ∃ s : ℝ, s^2 = 1 ∧ hinge s x z = y := by
  have hmid := (bend_pos h).1.ne'
  have hside := (bend_pos h).2.1.ne'
  have sq : inner3 (turn x z) y ^ 2 = altitude2 (inner3 x z) := by
    rw [gram_three,hx,hz,hy,swap_pair z y,hxy,hyz]
    unfold altitude2;ring
  have sg : ∃ s : ℝ, s^2 = 1 ∧ s*Real.sqrt (altitude2 (inner3 x z)) = inner3 (turn x z) y := by
    rw [← sq,Real.sqrt_sq_eq_abs]
    rcases le_total 0 (inner3 (turn x z) y) with h0|h0
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg h0]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h0];ring⟩
  obtain ⟨s,hs,he⟩ := sg
  refine ⟨s,hs,same_unit (hinge_unit hs h hx hz) hy ?_⟩
  rw [hinge,dot_addL,dot_mulL,dot_addL,dot_mulL,swap_pair z y,hxy,hyz,
    sideCoeff,he,div_mul_eq_mul_div,← pow_two,sq]
  unfold midCoeff altitude2
  field_simp
  ring

theorem turn_cont {α : Type} [TopologicalSpace α] {x z : α → V}
    (hx : Continuous x) (hz : Continuous z) : Continuous (fun a => turn (x a) (z a)) :=
  ((hx.snd.fst.mul hz.snd.snd).sub (hx.snd.snd.mul hz.snd.fst)).prodMk
    (((hx.snd.snd.mul hz.fst).sub (hx.fst.mul hz.snd.snd)).prodMk
      ((hx.fst.mul hz.snd.fst).sub (hx.snd.fst.mul hz.fst)))

theorem hinge_cont {x z : ℝ → V} (hx : Continuous x) (hz : Continuous z)
    (s t : ℝ) (h : Bends (x t) (z t)) : ContinuousAt (fun a => hinge s (x a) (z a)) t := by
  have g := dot_cont hx hz
  have k : Continuous (fun a => altitude2 (inner3 (x a) (z a))) :=
    (continuous_const.sub g).mul ((continuous_const.add g).sub continuous_const)
  have a : ContinuousAt (fun a => midCoeff (inner3 (x a) (z a))) t :=
    continuousAt_const.div (continuous_const.add g).continuousAt (bend_pos h).1.ne'
  have b : ContinuousAt (fun a => sideCoeff s (inner3 (x a) (z a))) t :=
    (continuous_const.mul (Real.continuous_sqrt.comp k)).continuousAt.div
      (continuous_const.sub (g.pow 2)).continuousAt (bend_pos h).2.1.ne'
  exact (a.smul (hx.add hz).continuousAt).add (b.smul (turn_cont hx hz).continuousAt)

theorem hinge_path {x z : ℝ → V} {y : V} (hx : Continuous x) (hz : Continuous z)
    (ux : ∀ t, sq3 (x t) = 1) (uy : sq3 y = 1) (uz : ∀ t, sq3 (z t) = 1)
    (hxy : inner3 (x 0) y = cap) (hyz : inner3 y (z 0) = cap) (h : Bends (x 0) (z 0)) :
    ∃ p : ℝ → V, p 0=y ∧ Regular p ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      sq3 (p t) = 1 ∧ inner3 (x t) (p t) = cap ∧ inner3 (p t) (z t) = cap := by
  obtain ⟨s,hs,he⟩ := hinge_original (ux 0) uy (uz 0) hxy hyz h
  have near : ∀ᶠ t in 𝓝 (0:ℝ), Bends (x t) (z t) :=
    (dot_cont hx hz).continuousAt.eventually (Ioo_mem_nhds h.1 h.2)
  exact ⟨fun t => hinge s (x t) (z t),he,
    near.mono (fun t ht => hinge_cont hx hz s t ht),
    near.mono fun t ht => ⟨hinge_unit hs ht (ux t) (uz t),
      hinge_left s ht (ux t),hinge_right s ht (uz t)⟩⟩

end Tammes23.Example
