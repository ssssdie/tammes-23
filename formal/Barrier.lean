import Chart
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Real

/-!
# A barrier for the whole component, not only for its chosen representative

The distance is for the fixed assignment found at the representative.
The cost excess ε is allowed to be negative in the hypotheses.
-/

noncomputable section
namespace Tammes23

def small : ℝ := 3 / 10^7
def reach : ℝ := 123 / 10^6
def budget : ℝ := 317 / 10^13
def barrier (d : ℝ) : ℝ := d * ((99999999 / 10^8) / 9007 - (8615 / 10^4) * d)
def growth (γ c d : ℝ) := γ*d*Real.sqrt (1-d^2/4) - ((1+c)/2)*d^2

theorem distance_from_template :
    (4:ℝ) * 21 * (3601/2^28)^2 + 4*budget^2 < reach^2 := by
  norm_num [budget, reach]

theorem growth_lower {d γ c : ℝ} (h0 : 0 ≤ d) (h : d ≤ reach)
    (hg : 1/9007 ≤ γ) (hc : c ≤ 723/1000) : barrier d ≤ growth γ c d := by
  have hs : 99999999/10^8 ≤ Real.sqrt (1-d^2/4) := by
    apply Real.le_sqrt_of_sq_le
    unfold reach at h
    nlinarith
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hg h0) hs
    (by norm_num : (0:ℝ) ≤ 99999999/10^8) (mul_nonneg (by linarith) h0)
  have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg d)
  unfold barrier growth
  linarith

theorem gap_forbidden {d : ℝ} (hl : small ≤ d) (hu : d ≤ reach) :
    budget < barrier d := by
  have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  unfold small reach at *
  unfold budget barrier
  linarith

theorem small_linear {d : ℝ} (h0 : 0 ≤ d) (hu : d ≤ small) :
    d / 9050 ≤ barrier d := by
  have h := mul_nonneg h0 (sub_nonneg.mpr hu)
  unfold small at *
  unfold barrier
  linarith

theorem local_isolation {d ε γ c : ℝ}
    (h0 : 0 ≤ d) (h : d ≤ reach) (hg : 1/9007 ≤ γ) (hc : c ≤ 723/1000)
    (hgrowth : growth γ c d ≤ ε) (he : ε ≤ budget) :
    d < small ∧ d ≤ 9050*ε := by
  have hq := le_trans (growth_lower h0 h hg hc) hgrowth
  have hs : d < small := by
    by_contra! hn
    exact (not_lt.mpr (hq.trans he)) (gap_forbidden hn h)
  exact ⟨hs, by linarith [small_linear h0 hs.le]⟩

theorem component_bound {X : Type*} [TopologicalSpace X] {S : Set X} {D ε : X → ℝ}
    {γ c : ℝ} (hg : 1/9007 ≤ γ) (hc : c ≤ 723/1000) (hS : IsPreconnected S)
    (hd : ContinuousOn D S) (hd0 : ∀ x ∈ S, 0 ≤ D x)
    (cost : ∀ x ∈ S, ε x ≤ budget)
    (rigidity : ∀ x ∈ S, D x ≤ reach → growth γ c (D x) ≤ ε x)
    (rep : ∃ x ∈ S, D x ≤ reach) :
    ∀ x ∈ S, D x < small ∧ D x ≤ 9050*ε x ∧ 0 ≤ ε x ∧ (ε x = 0 → D x = 0) := by
  have gap (x : X) (hx : x ∈ S) (hr : D x ≤ reach) :=
    local_isolation (hd0 x hx) hr hg hc (rigidity x hx hr) (cost x hx)
  obtain ⟨y,hy,hry⟩ := rep
  have hyl := (gap y hy hry).1
  intro x hx
  have hxl : D x < small := by
    by_contra! hge
    obtain ⟨z,hz,hz'⟩ := hS.intermediate_value₂ hy hx hd
      (continuousOn_const (c:=small)) hyl.le hge
    have hz0 : D z ≤ reach := hz'.trans_le (by norm_num [small,reach])
    exact (ne_of_lt (gap z hz hz0).1) hz'
  have hxr := hxl.le.trans (by norm_num [small,reach] : small ≤ reach)
  have hineq := (gap x hx hxr).2
  have hn := hd0 x hx
  exact ⟨hxl, hineq, by linarith, fun he => by linarith⟩

end Tammes23
