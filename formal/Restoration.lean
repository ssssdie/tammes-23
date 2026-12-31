import Clearance
import Islands

/-! # A nearby optimum without assuming a continuous choice of frame

The estimate here is deliberately coarse. Once a nearest optimum is
chosen it inherits the same bound. The strict path estimate and
uniqueness of that nearest optimum are proved separately.
-/

noncomputable section
namespace Tammes23.Chamber
open Finset
open Example (Packing Label Site Frame frames act first22 error OptimalCore Realization configs
  Order23 chosen cost Radius orient isometry cap dot_subL dot_subR swap_pair nz_length)
set_option maxHeartbeats 2700000
set_option maxRecDepth 6200

def err2 (y w : Packing) := ∑ i, chord (y i) (w i)

theorem chord_flip (x y : V) : chord x y = chord y x := by unfold chord; ring

theorem sq3_diff (x y : V) : sq3 (x-y)=chord x y := by
  simp only [sq3,inner3,chord,Prod.fst_sub,Prod.snd_sub]; ring

theorem cs_sq (v w : V) : (inner3 v w)^2 ≤ sq3 v*sq3 w := by
  have h := nz_length (Example.turn v w)
  rw [sq3,Example.cross_pair] at h
  rw [sq]
  exact sub_nonneg.mp h

theorem dot_capped {x y : V} {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hx : sq3 x ≤ a^2) (hy : sq3 y ≤ b^2) : |inner3 x y| ≤ a*b := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  exact (cs_sq x y).trans (mul_le_mul hx hy (nz_length _) (sq_nonneg _))

theorem err2_single (y z : Packing) (i : Label) : chord (y i) (z i) ≤ err2 y z :=
  single_le_sum (f:=fun j => chord (y j) (z j)) (fun _ _ => chord_nonneg _ _) (mem_univ i)

theorem err2_parts (y z : Packing) (f : Slot ≃ Label) (R : Frame) (hr : R ∈ frames) :
    err2 y z = chord (act R (y (f none))) (act R (z (f none))) +
      ∑ i : Site, chord (act R (y (f (some i)))) (act R (z (f (some i)))) := by
  unfold err2
  rw [← f.sum_comp (fun i => chord (y i) (z i)),Fintype.sum_option]
  simp only [Example.chord_invariant hr]

def restore (X : Site → V) (v : V) (f : Slot ≃ Label) (R : Frame) : Packing :=
  fun i => act (transpose R) (picture X v (f.symm i))

theorem restore_at (X : Site → V) (v : V) (f : Slot ≃ Label) {R : Frame}
    (hr : R ∈ frames) (j : Slot) : act R (restore X v f R (f j)) = picture X v j := by
  rw [restore,Equiv.symm_apply_apply,redo hr]

variable {c m : ℝ} {X : Site → V} {z y : Packing} {R : Frame}

theorem restore_feasible (h : Core X c) {v : V} (hv : v ∈ chamber X c)
    (f : Slot ≃ Label) (hr : R ∈ frames) : restore X v f R ∈ configs c := by
  have mh := model_feasible h hv
  have ident (i : Label) : restore X v f R i =
      act (transpose R) (model X v (numbered (f.symm i))) := by
    simp only [restore,model,Function.comp_apply,Equiv.symm_apply_apply]
  refine ⟨?_,?_⟩
  · intro i
    rw [ident,sq3,isometry (transpose_mem hr)]
    exact mh.1 _
  intro i j ne
  rw [ident,ident,isometry (transpose_mem hr)]
  exact mh.2 _ _ (numbered.injective.ne (f.symm.injective.ne ne))

theorem cap_bounds (h : Realization c z) :
    0 ≤ c ∧ c ≤ cap ∧ cap-c ≤ budget ∧ c + 9051*budget ≤ levelWide := by
  unfold cap budget levelWide
  constructor
  · linarith only [h.1]
  constructor
  · linarith only [h.2.1]
  constructor
  · linarith only [h.1]
  · linarith only [h.2.1]

theorem repair_last (real : Realization c z) (hx : Located (first22 z))
    (le : c≤m) (up : m≤cap) {v : V} (hu : sq3 v=1)
    (h : ∀ i, inner3 (first22 z i) v ≤ c+9051*(m-c)) :
    ∃ w ∈ chamber (first22 z) c, chord v w ≤ (120000*(m-c))^2 := by
  obtain ⟨hc,_,gap,wide⟩ := cap_bounds real
  have hb : m-c ≤ budget := by linarith only [up,gap]
  have near := safe_cap hx (y:=v) ⟨hu,fun i => by linarith only [wide,hb,h i]⟩
  let e := 9051*(m-c)
  have he : 0≤e := mul_nonneg (by norm_num) (sub_nonneg.mpr le)
  obtain ⟨h0,h1⟩ := free_fraction hb he le_rfl
  have h2 : fraction e ≤ 1 := by linarith
  have bound := mix_estimate hu safe_unit h0 h2 (by linarith only [near])
  have unit := unitized (by linarith only [bound.1] :
    0 < len (blend (fraction e) v safePoint))
  exact ⟨_,⟨unit,fun i => free_support hu safe_unit hc (located_core real).lt.le he h2
    (h i) (safe_slack hx (located_cosine real) i) near⟩,
    free_distance hu safe_unit (sub_nonneg.mpr le) hb he le_rfl near⟩

theorem restore_close (real : Realization c z) (hx : Located (first22 z))
    (le : c ≤ m) (up : m ≤ cap) (hy : y ∈ configs m) {π : Order23}
    (bound : error (first22 z) π y ≤ 9050*(m-c)) :
    ∃ w ∈ configs c, err2 y w ≤ (121000*(m-c))^2 := by
  obtain ⟨Q,hq,eq,_⟩ := Example.attained (first22 z) (chosen π y)
  let f := numbered.trans π
  let v := act Q (y (f none))
  let U (i : Site) := act Q (y (f (some i)))
  have hu : sq3 v=1 := by rw [sq3,show v=act Q _ by rfl,isometry hq]; exact hy.1 _
  have sh : ∑ i, chord (first22 z i) (U i) ≤ (9050*(m-c))^2 := by
    change ∑ i, chord (first22 z i) (Example.orient Q (chosen π y) i) ≤ _
    rw [Example.radius_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (eq.symm.trans_le bound) 2
  have hh (i : Site) : inner3 (first22 z i) v ≤ c+9051*(m-c) := by
    have hi : sq3 (first22 z i - U i) ≤ (9050*(m-c))^2 := by
      rw [sq3_diff]
      exact (single_le_sum (f:=fun j => chord (first22 z j) (U j))
        (fun _ _ => chord_nonneg _ _) (mem_univ i)).trans sh
    have b := (abs_le.mp (dot_capped (by linarith only [le] : 0≤9050*(m-c)) zero_le_one
      hi (by simpa using hu.le : sq3 v ≤ 1^2))).2
    have a : inner3 (U i) v ≤ m := by
      unfold U v
      rw [isometry hq]
      exact hy.2 _ _ (f.injective.ne (Option.some_ne_none _))
    rw [dot_subL] at b
    linarith only [b,a]
  obtain ⟨w,hw,b⟩ := repair_last real hx le up hu hh
  refine ⟨_,restore_feasible (located_core real) hw f hq,?_⟩
  rw [err2_parts y _ f Q hq]
  simp only [restore_at _ _ _ hq,picture]
  have hs (i : Site) : chord (U i) (first22 z i) = chord (first22 z i) (U i) := chord_flip _ _
  change chord v w + ∑ i, chord (U i) (first22 z i) ≤ _
  simp only [hs]
  linarith only [sh,b,sq_nonneg (m-c)]

theorem has_close_optimum (real : Realization c z) (hx : Located (first22 z))
    (opt : OptimalCore c z) (up : m ≤ cap) (hy : y ∈ configs m) :
    ∃ w ∈ configs c, err2 y w ≤ (121000*(m-c))^2 := by
  have hy' := Example.configs_mono up hy
  obtain ⟨π,a⟩ := opt.1 y hy'
  obtain ⟨le,_,bound,_⟩ := a y (mem_connectedComponentIn hy') m hy
  exact restore_close real hx le up hy bound

end Tammes23.Chamber
