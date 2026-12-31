import DualResidual

/-! # A packing and a quantitative isolation theorem for its core

The input to the last theorem consists only of a competing tuple in a
specified frame, its objective bound and the comparison radius. All
conditions on the centre, the contacts and the multipliers are proved.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

theorem alpha_nonneg (e : Edge) : 0 ≤ alpha none e := by
  apply div_nonneg _ (by norm_num)
  unfold mReal
  exact_mod_cast (column_balls e).1

theorem alpha_mass : ∑ e, alpha none e = 900699/100 := by
  unfold alpha mReal
  rw [← divide_sum,← Int.cast_sum,beta_sum]
  norm_num

theorem alpha_row (j : Col) : ∑ e, alpha (some j) e = 0 := by
  unfold alpha mReal
  rw [← divide_sum,← Int.cast_sum,reconstruct_sum,Int.cast_zero,zero_div]

theorem alpha_ball (e : Edge) : ∑ j, alpha (some j) e ^ 2 ≤ alpha none e ^ 2 := by
  simp only [alpha,mReal,div_pow,← divide_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← Int.cast_pow,← Int.cast_sum]
  exact_mod_cast (column_balls e).2

theorem actual_dual (x v : Site → V) {d B : ℝ}
    (hx : ∀ j, |diff (flat x) j| ≤ 10^15)
    (tangent : ∀ i, inner3 (x i) (v i) = 0) (gauge : Aligned x v)
    (hd : 0 ≤ d) (hv : ∑ j, flat v j^2 = d^2)
    (ha : ∀ e, variation x v e ≤ B) : 1/9007*d ≤ B := by
  refine one_sided_dual (alpha none) (fun j => alpha (some j)) alpha_nonneg
    alpha_mass alpha_ball alpha_row (variation x v) (flat v) hd hv ha ?_ ?_
  · simpa using real_action none x v hx tangent gauge hd hv
  · intro j
    simpa using real_action (some j) x v hx tangent gauge hd hv

def first22 (x : Label → V) (i : Site) := x ⟨i.val,by omega⟩

theorem near_box {w : W} (hw : ‖w‖ ≤ 1) (j : Col) :
    |diff (flat (fun i => pos w i.val)) j| ≤ 10^15 := by
  have bd : Small (axis (unpack (code j.1.val)) j.2) := by
    obtain ⟨h,k,l⟩ := coordinate_tests ⟨j.1.val,by omega⟩
    unfold axis
    split_ifs
    · exact h.1
    · exact k.1
    · exact l.1
  have hv : flat (fun i => pos w i.val) j = val (axis (unpack (code j.1.val)) j.2) w := by
    unfold flat pos vec axis
    split_ifs <;> rfl
  have h := val_err hw bd
  unfold base at h
  unfold diff centerI
  rw [hv,abs_le]
  rw [abs_le] at h
  constructor <;> linarith only [h]

def Radius (x y : Site → V) := Real.sqrt (∑ i, chord (x i) (y i))

theorem radius_sq (x y : Site → V) : ∑ i, chord (x i) (y i) = Radius x y ^ 2 :=
  (Real.sq_sqrt (sum_nonneg (fun i _ => chord_nonneg (x i) (y i)))).symm

theorem radius_zero {x y : Site → V} (hz : Radius x y = 0) : x = y := by
  funext i
  have h : chord (x i) (y i) ≤ ∑ j, chord (x j) (y j) :=
    single_le_sum (f:=fun j => chord (x j) (y j)) (fun _ _ => chord_nonneg _ _) (mem_univ i)
  rw [radius_sq,hz] at h
  unfold chord at h
  have hx := sq_nonneg ((x i).1-(y i).1)
  have hy := sq_nonneg ((x i).2.1-(y i).2.1)
  have hv := sq_nonneg ((x i).2.2-(y i).2.2)
  apply Prod.ext
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  apply Prod.ext
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

def UnitTuple (x : Site → V) := ∀ i, sq3 (x i) = 1
def Below (y : Site → V) (m : ℝ) := ∀ i j, i ≠ j → inner3 (y i) (y j) ≤ m

theorem actual_growth {x y : Site → V} {c m : ℝ} (hc : 0 ≤ c)
    (box : ∀ j, |diff (flat x) j| ≤ 10^15)
    (edges : ∀ e, inner3 (x (contact e).1) (x (contact e).2) = c)
    (ux : UnitTuple x) (uy : UnitTuple y) (gauge : Aligned x y) (hy : Below y m) :
    growth (1/9007) c (Radius x y) ≤ m-c := by
  refine nonlinear_growth ux uy (radius_sq x y) (Real.sqrt_nonneg _)
    (by norm_num) hc hy ?_
  intro B hb
  have hv : ∑ j, flat (tangentPart x y) j ^ 2 = speed2 x y := flat_sq _
  have hn : 0 ≤ speed2 x y := hv ▸ sum_nonneg (fun _ _ => sq_nonneg _)
  refine actual_dual x (tangentPart x y) box (fun i => proj_perp (ux i) (uy i))
    (projection_aligned gauge) (Real.sqrt_nonneg _) (hv.trans (Real.sq_sqrt hn).symm) ?_
  intro e
  exact hb _ _ (ne_of_lt (contact_test e).1) (edges e)

def Realization (c : ℝ) (z : Label → V) :=
  7228469848683996668960689935151773/10^34 < c ∧
  c < 7228469848683996668960689935151774/10^34 ∧
  (∀ i, inner3 (z i) (z i) = 1) ∧
  (∀ i j, i < j → if (i.val,j.val) ∈ contacts then
      inner3 (z i) (z j) = c else inner3 (z i) (z j) < c-1/10^6)

theorem located_example : ∃ (c : ℝ) (z : Label → V), Realization c z ∧
    (∀ j, |diff (flat (first22 z)) j| ≤ 10^15) ∧
    ∀ (y : Site → V) (m : ℝ), UnitTuple y → Aligned (first22 z) y → Below y m →
      growth (1/9007) c (Radius (first22 z) y) ≤ m-c := by
  obtain ⟨w,hw,sol⟩ := box_solution rows row_bounds
  obtain ⟨lo,hi⟩ := cosine_interval hw
  let c := val (scalar 55) w
  let z : Label → V := fun i => pos w i.val
  have unit (i : Label) : inner3 (z i) (z i) = 1 := by
    obtain ⟨k,hk⟩ := unit_indices i
    unfold z
    rw [from_witness w sol hk]
    norm_num [target,one,val,lin]
  have pair_eq {i j : ℕ} (ij : i < j) (he : (i,j) ∈ contacts) :
      inner3 (pos w i) (pos w j) = c := by
    obtain ⟨k,hk⟩ := contact_indices _ he
    simpa only [target,if_neg (ne_of_lt ij)] using from_witness w sol hk
  refine ⟨c,z,⟨lo,hi,unit,?_⟩,near_box hw,?_⟩
  · intro i j hij
    split
    · exact pair_eq hij (by assumption)
    · exact other_slack hw hij (by assumption)
  · intro y m uy gauge hy
    have edge (e : Edge) :
        inner3 (first22 z (contact e).1) (first22 z (contact e).2) = c :=
      pair_eq (contact_test e).1 (contact_test e).2
    exact actual_growth (by unfold c; linarith only [lo]) (near_box hw) edge
      (fun i => unit ⟨i.val,by omega⟩) uy gauge hy

theorem growth_example : ∃ (c : ℝ) (z : Label → V), Realization c z ∧
    ∀ (y : Site → V) (m : ℝ), UnitTuple y → Aligned (first22 z) y → Below y m →
      growth (1/9007) c (Radius (first22 z) y) ≤ m-c := by
  obtain ⟨c,z,hz,_,g⟩ := located_example
  exact ⟨c,z,hz,g⟩

/-- Real packing and isolation of its first 22 sites in the rotation slice. -/
theorem locked_packing : ∃ (c : ℝ) (z : Fin 23 → V), Realization c z ∧
    ∀ (y : Fin 22 → V) (m : ℝ), UnitTuple y → Aligned (first22 z) y → Below y m →
      m ≤ 7228469849/10^10 → Radius (first22 z) y ≤ 123/10^6 →
      c ≤ m ∧ Radius (first22 z) y < 3/10^7 ∧
      Radius (first22 z) y ≤ 9050*(m-c) ∧ (m ≤ c → first22 z = y) := by
  obtain ⟨c,z,hz,g⟩ := growth_example
  refine ⟨c,z,hz,?_⟩
  intro y m uy gauge hy hm hr
  have h0 : 0 ≤ Radius (first22 z) y := Real.sqrt_nonneg _
  obtain ⟨hs,hl⟩ := local_isolation h0 hr le_rfl (by linarith only [hz.2.1])
    (g y m uy gauge hy) (by unfold budget; linarith only [hz.1,hm])
  exact ⟨by linarith,hs,hl,fun he => radius_zero (by linarith)⟩

end Tammes23.Example
