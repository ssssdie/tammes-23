import FrameChange

/-! # A nearest optimum exists and has stationary frame -/

noncomputable section
namespace Tammes23.Chamber
open Finset
open Example (Site Label Packing Frame frames act isometry dot_subL dot_subR dot_mulL dot_mulR
  dot_addL dot_addR swap_pair turn nz_length Realization OptimalCore first22 cap configs)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600

def Nearest (c : ℝ) (y w : Packing) : Prop :=
  w ∈ configs c ∧ ∀ v ∈ configs c, err2 y w ≤ err2 y v

theorem err2_cont {A : Type} [TopologicalSpace A] {f g : A → Packing}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => err2 (f a) (g a) := by
  apply continuous_finset_sum
  intro i _
  have h := (continuous_apply i).comp hf
  have k := (continuous_apply i).comp hg
  exact (((h.fst.sub k.fst).pow 2).add ((h.snd.fst.sub k.snd.fst).pow 2)).add
    ((h.snd.snd.sub k.snd.snd).pow 2)

variable {c m : ℝ} {z y w v : Packing} {X : Site → V} {R Q : Frame} {f : Slot ≃ Label}

theorem optimal_compact (hz : Realization c z) (opt : OptimalCore c z) (hx : Located (first22 z)) :
    IsCompact (configs c) := by
  have p := pyramid hx (located_cosine hz)
  obtain ⟨F,_⟩ := product_space hz opt p
  letI : CompactSpace OGroup := isCompact_iff_compactSpace.mp Example.frames_compact
  letI : CompactSpace (chamber (first22 z) c) := isCompact_iff_compactSpace.mp (chamber_compact _ _)
  letI : CompactSpace Bary := (homeo p).compactSpace
  exact isCompact_iff_compactSpace.mpr F.compactSpace

theorem nearest_exists (hz : Realization c z) (opt : OptimalCore c z) (hx : Located (first22 z))
    (y : Packing) : ∃ w, Nearest c y w := by
  obtain ⟨w,hw,h⟩ := (optimal_compact hz opt hx).exists_isMinOn
    ⟨z,Example.realized_feasible hz⟩
    (err2_cont (f:=fun _ : Packing => y) (g:=id) continuous_const continuous_id).continuousOn
  exact ⟨w,hw,fun _ hv => h hv⟩

theorem Nearest.short (h : Nearest c y w) (hz : Realization c z)
    (hx : Located (first22 z)) (opt : OptimalCore c z) (up : m ≤ cap) (hy : y ∈ configs m) :
    err2 y w ≤ (121000*(m-c))^2 := by
  obtain ⟨v,hv,le⟩ := has_close_optimum hz hx opt up hy
  exact (h.2 _ hv).trans le

theorem Nearest.connected (h : Nearest c y w) (hz : Realization c z)
    (hx : Located (first22 z)) (opt : OptimalCore c z) (up : m ≤ cap) (hy : y ∈ configs m) :
    w ∈ connectedComponentIn (configs m) y :=
  path_connects hy h.1 (opt.2.1 m y hy) (by linarith only [(cap_bounds hz).2.2.1,up])
    (h.short hz hx opt up hy)

def placed (X : Site → V) (x : V) (f : Slot ≃ Label) (R : Frame) : Packing :=
  fun j => act R (picture X x (f.symm j))

theorem place_at (X : Site → V) (x : V) (f : Slot ≃ Label) (R : Frame) (i : Slot) :
    placed X x f R (f i) = act R (picture X x i) := by
  simp only [placed,Equiv.symm_apply_apply]

theorem place_valid (core : Core X c) {x : V} (h : x ∈ chamber X c)
    (f : Slot ≃ Label) (hr : R ∈ frames) : placed X x f R ∈ configs c := by
  have mh := model_feasible core h
  have ident (i : Label) : placed X x f R i =
      act R (model X x (numbered (f.symm i))) := by
    simp only [placed,model,Function.comp_apply,Equiv.symm_apply_apply]
  refine ⟨?_,?_⟩
  · intro i
    rw [ident,sq3,isometry hr];exact mh.1 _
  intro i j ne
  rw [ident,ident,isometry hr]
  exact mh.2 _ _ (numbered.injective.ne (f.symm.injective.ne ne))

def localY (y : Packing) (f : Slot ≃ Label) (R : Frame) (i : Slot) :=
  act (transpose R) (y (f i))

theorem cost_slots (y : Packing) (X : Site → V) (x : V)
    (f : Slot ≃ Label) (hr : R ∈ frames) :
    err2 y (placed X x f R) = ∑ i, chord (localY y f R i) (picture X x i) := by
  unfold err2
  rw [← f.sum_comp (fun i => chord (y i) (placed X x f R i))]
  apply sum_congr rfl
  intro i _
  rw [place_at,← Example.chord_invariant (transpose_mem hr),undo hr]
  rfl

theorem local_best (y : Packing) (core : Core X c) {x : V} (hr : R ∈ frames)
    (h : Nearest c y (placed X x f R)) :
    ∀ v ∈ chamber X c, chord (localY y f R none) x ≤ chord (localY y f R none) v := by
  intro v hv
  have le := h.2 _ (place_valid core hv f hr)
  rw [cost_slots _ _ x f hr,cost_slots _ _ v f hr,Fintype.sum_option,Fintype.sum_option] at le
  exact le_of_add_le_add_right le

theorem vary_frame (y : Packing) (X : Site → V) (x : V)
    (f : Slot ≃ Label) (hr : R ∈ frames) (u : V) (t : ℝ) :
    ∃ Q ∈ frames, err2 y (placed X x f Q) =
      ∑ i, chord (localY y f R i) (Example.spin u t (picture X x i)) := by
  let S := Example.spinFrame u t Example.standard
  have hs : S ∈ frames := Example.spin_mem Example.standard_mem u t
  let T : Frame := fun i => act R (S i)
  have ht : T ∈ frames := by
    intro i j
    change inner3 (act R (S i)) (act R (S j)) = _
    rw [isometry hr]
    exact hs i j
  refine ⟨T,ht,?_⟩
  unfold err2
  rw [← f.sum_comp (fun i => chord (y i) (placed X x f T i))]
  apply sum_congr rfl
  intro i _
  have eq (a : V) : act T a = act R (act S a) := by
    simp only [T,act,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [place_at,eq,← Example.chord_invariant (transpose_mem hr),undo hr]
  simp only [S,Example.spin_act,Example.act_standard,localY]

theorem stationary (y : Packing) (core : Core X c) {x : V} (hx : x ∈ chamber X c)
    (hr : R ∈ frames) (h : Nearest c y (placed X x f R)) (u : V) :
    ∑ i, inner3 (turn u (picture X x i)) (localY y f R i-picture X x i) = 0 := by
  let a := localY y f R
  let b := picture X x
  have eq : ∑ i, inner3 (turn u (a i)) (b i) = 0 := by
    apply Example.slope_zero (a:=∑ i, Example.transverse u (a i) (b i))
    intro t
    obtain ⟨Q,hq,he⟩ := vary_frame y X x f hr u t
    have le := h.2 _ (place_valid core hx f hq)
    rw [he,cost_slots y X x f hr] at le
    have diff := mul_nonneg (Example.positive_den u t).le (sub_nonneg.mpr le)
    rw [← sum_sub_distrib,mul_sum] at diff
    simp only [Example.spin_change,sum_sub_distrib,← mul_sum] at diff
    exact diff
  have id (i : Slot) : inner3 (turn u (b i)) (a i-b i) = -inner3 (turn u (a i)) (b i) := by
    rw [dot_subR,swap_pair,Example.skew]
    have zero := Example.skew u (b i) (b i)
    rw [swap_pair] at zero
    linarith only [zero]
  change ∑ i, inner3 (turn u (b i)) (a i-b i) = 0
  simp only [id,sum_neg_distrib,eq,neg_zero]

end Tammes23.Chamber
