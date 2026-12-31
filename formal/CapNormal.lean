import InnerArc

/-! # A normal inequality at arbitrary points of the free chamber

It includes sides, corners and the interior in one comparison.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site dot_subL dot_subR dot_mulR dot_addR swap_pair)
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

theorem square_compare (a x y : V) : chord a y = chord a x + chord x y -
    2*inner3 (a-x) (y-x) := by
  simp only [inner3,chord,Prod.fst_sub,Prod.snd_sub]
  ring

theorem arc_displacement {x y : V} (h : sq3 x=1) (k : sq3 y=1) (near : len (x-y) ≤ 1/2000)
    (small : len (safePoint-arc x y) ≤ 1/4000) :
    chord x (unitize (movedPoint x y)) ≤ (11/10000)^2*chord x y := by
  have err := moved_error h k near small
  have e : arc x y-x=portion • (y-x) := by rw [arc,blend_vec,add_sub_cancel_left]
  have a := len_chain (unitize (movedPoint x y)) (arc x y) x
  rw [e,len_scale portion_ok.1.le,len_flip y x] at a
  have eq : len (x-y)^2=chord x y := by rw [len_sq,sq3_diff]
  have m := mul_le_mul_of_nonneg_left near (len_nonneg (x-y))
  have le : len (unitize (movedPoint x y)-x) ≤ (11/10000)*len (x-y) := by
    unfold portion at a err
    linarith only [err,a,eq,m,len_nonneg (x-y)]
  have q := pow_le_pow_left₀ (len_nonneg _) le 2
  rw [mul_pow,eq,len_sq,sq3_diff,chord_flip] at q
  exact q

theorem cap_normal {X : Site → V} {c : ℝ} {a x y : V} (hx : Located X)
    (hc : Sat threshold c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : c ≤ levelWide)
    (h : x ∈ chamber X c) (k : y ∈ chamber X c)
    (short : len (a-x) ≤ 4/10^6)
    (best : ∀ w ∈ chamber X c, chord a x ≤ chord a w) :
    inner3 (a-x) (y-x) ≤ 1/1000 * chord x y := by
  obtain ⟨near,small⟩ := chamber_tiny hx hu h k
  let w := unitize (movedPoint x y)
  have le := best w (moved_feasible hx hc hc0 hc1 hu h k)
  rw [square_compare a x w] at le
  have err : len (w-arc x y) ≤ 15*portion*chord x y := moved_error h.1 k.1 near small
  have cs := ((abs_le.mp (abs_dot3 (a-x) (w-arc x y))).1)
  have cb := mul_le_mul short err (len_nonneg _) (by norm_num)
  have eq : inner3 (a-x) (w-arc x y) =
      inner3 (a-x) (w-x) - portion * inner3 (a-x) (y-x) := by
    rw [arc,blend_vec,dot_subR,dot_addR,dot_mulR,dot_subR _ w x]
    ring
  have disp : chord x w ≤ (11/10000)^2*chord x y := arc_displacement h.1 k.1 near small
  unfold portion at eq cb
  linarith only [eq,cb,cs,le,disp,chord_nonneg x y]

end Tammes23.Chamber
