import Growth

/-!
# Returning to the exact chamber and improving every pair

All bounds use chordal coordinates. No differentiability assumption on
the active constraints is made. Clearance.lean supplies the required
radius bound for an enlarged chamber about a rational unit direction.
-/

noncomputable section
namespace Tammes23

def blend (t : ℝ) (x z : V) : V :=
  ((1-t)*x.1+t*z.1,(1-t)*x.2.1+t*z.2.1,(1-t)*x.2.2+t*z.2.2)
def len (x : V) := Real.sqrt (sq3 x)
def unitize (x : V) : V := (x.1/len x,x.2.1/len x,x.2.2/len x)
def step (t : ℝ) (x z : V) := unitize (blend t x z)

theorem len_sq (v : V) : len v ^ 2 = sq3 v := by
  unfold len
  apply Real.sq_sqrt
  unfold sq3 inner3
  nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]

theorem len_nonneg (v : V) : 0 ≤ len v := Real.sqrt_nonneg _

theorem unitized {v : V} (hv : 0 < len v) : sq3 (unitize v) = 1 := by
  have h := len_sq v
  simp only [unitize, sq3, inner3] at *
  field_simp
  nlinarith

theorem unit_upper {u v : V} (hu : sq3 u = 1) (hv : sq3 v = 1) :
    inner3 u v ≤ 1 := by rw [unit_dot hu hv]; linarith [chord_nonneg u v]

theorem blend_norm {x z : V} (hx : sq3 x = 1) (hz : sq3 z = 1) (t : ℝ) :
    len (blend t x z)^2 = 1-t*(1-t)*chord x z := by
  rw [len_sq]
  have id : sq3 (blend t x z) = (1-t)*sq3 x+t*sq3 z-t*(1-t)*chord x z := by
    simp only [sq3, inner3, blend, chord]
    ring
  rw [id, hx, hz]
  ring

theorem mix_estimate {x z : V} (hx : sq3 x = 1) (hz : sq3 z = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : chord x z ≤ 1/100) :
    99/100 ≤ len (blend t x z) ∧ len (blend t x z) ≤ 1 ∧
    1-len (blend t x z) ≤ 51/100*(t*(1-t))*chord x z := by
  have hsq := blend_norm hx hz t
  have hp := len_nonneg (blend t x z)
  have he := chord_nonneg x z
  have h0 := mul_nonneg ht (sub_nonneg.mpr ht')
  have h1 : t*(1-t) ≤ 1 := by nlinarith
  have hl : 99/100 ≤ len (blend t x z) := by
    have hle := mul_le_mul h1 h he zero_le_one
    nlinarith
  have hu : len (blend t x z) ≤ 1 := by nlinarith [mul_nonneg h0 he]
  refine ⟨hl,hu,?_⟩
  have hh := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  linarith

theorem comparison (x z y w : V) (t : ℝ) :
    inner3 (blend t x z) (blend t y w) =
    (1-t)*inner3 x y+t*inner3 z w - t*(1-t)*
      ((z.1-x.1)*(w.1-y.1)+(z.2.1-x.2.1)*(w.2.1-y.2.1)+(z.2.2-x.2.2)*(w.2.2-y.2.2)) := by
  simp only [inner3, blend]
  ring

theorem normalize_pair {v w : V} (hv : 0 < len v) (hw : 0 < len w)
    (hv' : len v ≤ 1) (hw' : len w ≤ 1) :
    inner3 (unitize v) (unitize w) ≤ inner3 v w + (1-len v) + (1-len w) := by
  have cap := unit_upper (unitized hv) (unitized hw)
  have id : len v * len w * inner3 (unitize v) (unitize w) = inner3 v w := by
    simp only [inner3, unitize]
    field_simp
  have hle := mul_le_mul hv' hw' hw.le zero_le_one
  have hh := mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hw')
  linarith [mul_nonneg (show 0 ≤ 1-len v*len w by linarith) (sub_nonneg.mpr cap)]

theorem total_error {η h : ℝ} (h0 : 0 ≤ η) (hb : η ≤ budget)
    (hs : h ≤ (9070*η)^2) : h ≤ 1/100 ∧ 101/100*h ≤ 3*η/1000 := by
  unfold budget at hb
  have h1 := mul_le_mul_of_nonneg_left hb h0
  constructor <;> linarith

/-- The pair estimate along the normalized straight-line homotopy. -/
theorem pair_interpolation {x z y w : V} (hx : sq3 x = 1) (hz : sq3 z = 1)
    (hy : sq3 y = 1) (hw : sq3 w = 1) {t c η : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (before : inner3 x y ≤ c+η) (after : inner3 z w ≤ c)
    {b : ℝ} (hsmall : chord x z + chord y w ≤ 1/100)
    (hm : 101/100*(chord x z + chord y w) ≤ b*η) :
    inner3 (step t x z) (step t y w) ≤ c + (1-t)*(1+b*t)*η := by
  have hd := mul_nonneg ht (sub_nonneg.mpr ht')
  have hdot : -((z.1-x.1)*(w.1-y.1)+(z.2.1-x.2.1)*(w.2.1-y.2.1)+
      (z.2.2-x.2.2)*(w.2.2-y.2.2)) ≤ (chord x z+chord y w)/2 := by
    unfold chord
    nlinarith [sq_nonneg (z.1-x.1+w.1-y.1), sq_nonneg (z.2.1-x.2.1+w.2.1-y.2.1),
      sq_nonneg (z.2.2-x.2.2+w.2.2-y.2.2)]
  obtain ⟨hl,hu,hh⟩ := mix_estimate hx hz ht ht' (by linarith [chord_nonneg y w])
  obtain ⟨hl',hu',hh'⟩ := mix_estimate hy hw ht ht' (by linarith [chord_nonneg x z])
  unfold step
  apply le_trans (normalize_pair (by linarith : 0 < len (blend t x z))
    (by linarith : 0 < len (blend t y w)) hu hu')
  rw [comparison]
  linarith [mul_le_mul_of_nonneg_left hdot hd, mul_le_mul_of_nonneg_left hm hd,
    mul_le_mul_of_nonneg_left before (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left after ht]

theorem repair_path {x z y w : V} (hx : sq3 x = 1) (hz : sq3 z = 1)
    (hy : sq3 y = 1) (hw : sq3 w = 1) {t c η : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h0 : 0 ≤ η) (hb : η ≤ budget)
    (before : inner3 x y ≤ c+η) (after : inner3 z w ≤ c)
    (hs : chord x z + chord y w ≤ (9070*η)^2) :
    inner3 (step t x z) (step t y w) ≤ c + (1-t)*(1+3*t/1000)*η := by
  obtain ⟨hs',hm⟩ := total_error h0 hb hs
  have a := pair_interpolation hx hz hy hw ht ht' before after (b:=3/1000) hs' (by linarith)
  linarith

def fraction (e : ℝ) : ℝ := e / (19/10^6)
theorem free_fraction {η e : ℝ} (hb : η ≤ budget) (he : 0 ≤ e) (hr : e ≤ 9051*η) :
    0 ≤ fraction e ∧ fraction e ≤ 16/1000 := by
  unfold budget at hb
  unfold fraction
  constructor <;> linarith

theorem free_support {a y p : V} {c e : ℝ} (hy : sq3 y = 1) (hp : sq3 p = 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 ≤ e) (hu : fraction e ≤ 1)
    (start : inner3 a y ≤ c+e) (center : inner3 a p ≤ c-198/10^7)
    (near : chord y p ≤ (1/4000)^2) :
    inner3 a (step (fraction e) y p) ≤ c := by
  let u := fraction e
  let v := blend u y p
  have ht : 0 ≤ u := by unfold u fraction; positivity
  have ht' : u ≤ 1 := hu
  have norm := mix_estimate hy hp ht ht' (by linarith)
  have hpos : 0 < len v := by unfold v; linarith [norm.1]
  have loss : 1-len v ≤ u/4000^2 := by
    have h1 := mul_le_mul_of_nonneg_left near ht
    have h2 := mul_le_mul_of_nonneg_right (show u*(1-u) ≤ u by nlinarith)
      (chord_nonneg y p)
    unfold v; linarith [norm.2.2]
  have bound : inner3 a v ≤ c-8/10^7*u := by
    have id : inner3 a v = (1-u)*inner3 a y+u*inner3 a p := by
      simp only [v, blend, inner3]; ring
    have heq : e = u*(19/10^6) := by unfold u fraction; ring
    linarith [mul_le_mul_of_nonneg_left start (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left center ht, mul_nonneg ht he]
  have ratio : inner3 a (unitize v) = inner3 a v / len v := by
    simp only [unitize, inner3]; ring
  change inner3 a (unitize v) ≤ c
  rw [ratio, div_le_iff₀ hpos]
  linarith [mul_le_mul_of_nonneg_left loss hc, mul_le_mul_of_nonneg_right hc' ht]

theorem free_distance {y p : V} {η e : ℝ} (hy : sq3 y = 1) (hp : sq3 p = 1)
    (h0 : 0 ≤ η) (hb : η ≤ budget) (he : 0 ≤ e) (hr : e ≤ 9051*η)
    (near : chord y p ≤ (1/4000)^2) :
    chord y (step (fraction e) y p) ≤ (120000*η)^2 := by
  let u := fraction e
  let v := blend u y p
  obtain ⟨htu,hu⟩ := free_fraction hb he hr
  have ht : 0 ≤ u := htu
  have ht' : u ≤ 1 := by unfold u; linarith
  have hh := (mix_estimate hy hp ht ht' (by linarith)).1
  have hlen : 99/100 ≤ len v := hh
  have hpos : 0 < len v := by linarith
  have identity : len v * chord y (unitize v) + (1-len v)^2 = chord y v := by
    have hs := len_sq v
    have hu1 := unit_dot hy (unitized hpos)
    have ratio : len v * inner3 y (unitize v) = inner3 y v := by
      simp only [inner3, unitize]; field_simp
    have hv : chord y v = 1+sq3 v-2*inner3 y v := by
      unfold chord sq3 inner3 at *
      nlinarith
    linarith [congrArg (fun r : ℝ => len v*r) hu1]
  have dist : chord y v = u^2*chord y p := by
    simp only [v, blend, chord]; ring
  have hu2 : u^2 ≤ (9051*η / (19/10^6))^2 := by
    have h : u ≤ 9051*η/(19/10^6) := by unfold u fraction; linarith
    nlinarith
  have hmax := mul_le_mul hu2 near (chord_nonneg y p) (sq_nonneg _)
  change chord y (unitize v) ≤ _
  linarith [sq_nonneg (1-len v), sq_nonneg η, mul_le_mul_of_nonneg_right hlen
    (chord_nonneg y (unitize v))]

end Tammes23
