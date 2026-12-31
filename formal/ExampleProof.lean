import ExampleRows

/-! # Exact realization, including the free vertex at the (5,16) corner

No field equation, numerical root, matrix inverse or inequality on the
coordinates is a hypothesis of the final theorem. The integer array is
used only through the checked facts in ExampleRows.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def pos (w : W) (i : ℕ) := vec (unpack (code i)) w

theorem negate_scalar (i : ℤ) (w : W) :
    val (scalar (-i)) w = -val (scalar i) w := by
  simp only [val,scalar,lin,Int.natAbs_neg,Int.sign_neg,neg_mul,Int.cast_neg,
    sum_neg_distrib,← neg_add,neg_div]

theorem reflect_pair (a b : Code) (w : W) :
    inner3 (vec (unpack (mirror a)) w) (vec (unpack (mirror b)) w) =
      inner3 (vec (unpack a) w) (vec (unpack b) w) := by
  simp only [inner3,vec,unpack,mirror,negate_scalar,neg_mul_neg]

theorem swap_pair (a b : V) : inner3 a b = inner3 b a := by
  unfold inner3; ring

theorem equivalent_product {a b x y : Code} (w : W) (he : EquivalentCodes a b x y) :
    inner3 (vec (unpack a) w) (vec (unpack b) w) =
      inner3 (vec (unpack x) w) (vec (unpack y) w) := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact swap_pair _ _
  · exact reflect_pair _ _ _
  · exact (reflect_pair _ _ _).trans (swap_pair _ _)

theorem from_witness (w : W) (sol : ∀ k : Idx,
    inner3 (vec (rows k).p w) (vec (rows k).q w) = val (rows k).t w)
    {i j : ℕ} {k : Idx} (h : Witness i j (pair k)) :
    inner3 (pos w i) (pos w j) = val (target i j) w := by
  have ht : target i j = target (pair k).1 (pair k).2 := by
    unfold target
    simp only [h.1]
  rw [ht]
  exact (equivalent_product w h.2).trans (sol k)

def base (a : Aff) : ℝ := a.b/10^50

theorem val_err {w : W} (hw : ‖w‖ ≤ 1) {a : Aff} (ha : Small a) :
    |val a w - base a| ≤ 1/10^35 := by
  have e := small_lin ha w
  unfold val base
  rw [abs_le] at e ⊢
  constructor <;> linarith

theorem base_bound {a : Aff} (ha : Bounded a) : |base a| ≤ 1 := by
  have h : |(a.b:ℝ)| ≤ 10^50 := by exact_mod_cast ha.2
  unfold base
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem product_err {w : W} (hw : ‖w‖ ≤ 1) {a b : Aff} (ha : Bounded a) (hb : Bounded b) :
    |val a w*val b w-base a*base b| ≤ 3/10^35 := by
  have h : |val a w| ≤ 2 := by
    have e := val_err hw ha.1
    have u := base_bound ha
    rw [abs_le] at e u ⊢
    constructor <;> linarith
  rw [show val a w*val b w-base a*base b =
    val a w*(val b w-base b)+(val a w-base a)*base b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul h (val_err hw hb.1) (abs_nonneg _) (by norm_num),
    mul_le_mul (val_err hw ha.1) (base_bound hb) (abs_nonneg _) (by norm_num)]

theorem other_slack {w : W} (hw : ‖w‖ ≤ 1) {i j : Label} (h : i < j)
    (hne : (i.val,j.val) ∉ contacts) :
    inner3 (pos w i.val) (pos w j.val) < val (scalar 55) w - 1/10^6 := by
  let p := unpack (code i.val)
  let q := unpack (code j.val)
  have hne' : i.val ≠ j.val := Nat.ne_of_lt h
  have h0 : (constant (equation i.val j.val):ℝ) < -(2*10^94) := by
    exact_mod_cast other_pairs i j h hne
  have h1 : base p.1 * base q.1 + base p.2.1 * base q.2.1 +
      base p.2.2 * base q.2.2 - base (scalar 55) < -(2/10^6) := by
    simp only [constant,equation,target,if_neg hne',Int.cast_sub,Int.cast_add,
      Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h0
    unfold p q base
    linarith only [h0]
  obtain ⟨a,b,d⟩ := coordinate_tests i
  obtain ⟨e,f,g⟩ := coordinate_tests j
  have ax := product_err hw a e
  have ay := product_err hw b f
  have az := product_err hw d g
  have ac := val_err hw scalar_tests.1
  rw [abs_le] at ax ay az ac
  unfold p q at h1
  simp only [pos,vec,inner3]
  linarith only [h1,ax,ay,az,ac]

theorem cosine_interval {w : W} (hw : ‖w‖ ≤ 1) :
    7228469848683996668960689935151773/10^34 < val (scalar 55) w ∧
    val (scalar 55) w < 7228469848683996668960689935151774/10^34 := by
  have h1 : (7228469848683996668960689935151773:ℝ)*10^16+10^15 < (scalar 55).b := by
    exact_mod_cast scalar_tests.2.1
  have h2 : ((scalar 55).b:ℝ) < 7228469848683996668960689935151774*10^16-10^15 := by
    exact_mod_cast scalar_tests.2.2
  have h3 := val_err hw scalar_tests.1
  rw [abs_le] at h3
  unfold base at h3
  constructor <;> linarith

/-- A packing with the stated common cosine and precisely the 45 listed
    contacts; every other pair has slack larger than one millionth. -/
theorem exact_realization :
    ∃ (c : ℝ) (x : Fin 23 → V),
      7228469848683996668960689935151773/10^34 < c ∧
      c < 7228469848683996668960689935151774/10^34 ∧
      (∀ i, inner3 (x i) (x i) = 1) ∧
      (∀ i j, i < j → if (i.val,j.val) ∈ contacts then
          inner3 (x i) (x j) = c else inner3 (x i) (x j) < c-1/10^6) := by
  obtain ⟨w,hw,sol⟩ := box_solution rows row_bounds
  obtain ⟨lo,hi⟩ := cosine_interval hw
  refine ⟨val (scalar 55) w,fun i => pos w i.val,lo,hi,?_,?_⟩
  · intro i
    obtain ⟨k,hk⟩ := unit_indices i
    rw [from_witness w sol hk]
    norm_num [target,one,val,lin]
  · intro i j hij
    split
    · rename_i he
      obtain ⟨k,hk⟩ := contact_indices _ he
      have hh : i.val ≠ j.val := Nat.ne_of_lt hij
      simpa only [target,if_neg hh] using from_witness w sol hk
    · exact other_slack hw hij (by assumption)

/-- Standalone feasibility bound, not referring to an input table. -/
theorem certified_code :
    ∃ x : Fin 23 → V, Function.Injective x ∧
      (∀ i, inner3 (x i) (x i) = 1) ∧
      ∀ i j, i ≠ j →
        inner3 (x i) (x j) < 7228469848683996668960689935151774/10^34 := by
  obtain ⟨c,x,_,hi,unit,h⟩ := exact_realization
  have lt (i j : Fin 23) (ij : i < j) : inner3 (x i) (x j) ≤ c := by
    have h1 := h i j ij
    split at h1 <;> linarith
  have all (i j : Fin 23) (ij : i ≠ j) : inner3 (x i) (x j) ≤ c := by
    rcases lt_or_gt_of_ne ij with hlt|hgt
    · exact lt i j hlt
    · rw [swap_pair]; exact lt j i hgt
  refine ⟨x,?_,unit,fun i j ij => lt_of_le_of_lt (all i j ij) hi⟩
  intro i j he
  by_contra ij
  have h1 := all i j ij
  rw [he,unit] at h1
  linarith

end Tammes23.Example
