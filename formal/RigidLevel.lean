import Reduction

/-! # Maximizing the number of contacts inside an arbitrary component

The selected network is kept fixed afterwards. Its realization set in
the component is compact and contains every sufficiently short motion
which preserves its equalities and the unit constraints.
-/

noncomputable section
namespace Tammes23.Example
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

abbrev Network := Label → Label → Prop
def link (w : Packing) : Network := fun i j => inner3 (w i) (w j) = cap
def locked (G : Network) (w : Packing) := ∀ i j, G i j → link w i j
def spherical (w : Packing) := ∀ i, sq3 (w i) = 1
def Regular {α : Type} [TopologicalSpace α] (f : ℝ → α) :=
  ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt f t

structure Level (G : Network) (S : Set Packing) : Prop where
  compact : IsCompact S
  inhabited : S.Nonempty
  good : S ⊆ configs cap
  exact_edges : ∀ w ∈ S, ∀ i j, G i j ↔ link w i j
  stable : ∀ w ∈ S, ∀ f : ℝ → Packing, f 0 = w → Regular f →
    (∀ᶠ t in 𝓝 (0:ℝ), spherical (f t) ∧ locked G (f t)) →
    ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ S

theorem unit_box {x : V} (h : sq3 x = 1) :
    ((-1,-1,-1):V) ≤ x ∧ x ≤ ((1,1,1):V) := by
  unfold sq3 inner3 at h
  have hb : |x.1| ≤ 1 ∧ |x.2.1| ≤ 1 ∧ |x.2.2| ≤ 1 := by
    simp only [← sq_le_one_iff_abs_le_one]
    refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]
  simp only [abs_le] at hb
  obtain ⟨a,b,c⟩ := hb
  exact ⟨⟨a.1,b.1,c.1⟩,a.2,b.2,c.2⟩

theorem closed_all {α ι : Type} [TopologicalSpace α] {P : ι → α → Prop}
    (h : ∀ i, IsClosed {a | P i a}) : IsClosed {a | ∀ i, P i a} := by
  rw [show {a | ∀ i, P i a} = ⋂ i, {a | P i a} by ext; simp]
  exact isClosed_iInter h

theorem configs_compact : IsCompact (configs cap) := by
  have hu : IsClosed {w : Packing | ∀ i, sq3 (w i) = 1} := by
    apply closed_all
    intro i
    exact isClosed_eq (dot_cont (continuous_apply i) (continuous_apply i)) continuous_const
  have hc : IsClosed {w : Packing | ∀ i j, i ≠ j → inner3 (w i) (w j) ≤ cap} := by
    apply closed_all; intro i
    apply closed_all; intro j
    by_cases hij : i=j
    · simp [hij]
    simp only [hij,ne_eq,not_false_eq_true,true_implies]
    exact isClosed_le (dot_cont (continuous_apply i) (continuous_apply j)) continuous_const
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a:=fun _ : Label => ((-1,-1,-1):V)) (b:=fun _ => ((1,1,1):V))) (hu.inter hc)
  intro w hw
  exact ⟨fun i => (unit_box (hw.1 i)).1,fun i => (unit_box (hw.1 i)).2⟩

theorem compact_component {y : Packing} (hy : y ∈ configs cap) :
    IsCompact (connectedComponentIn (configs cap) y) := by
  letI : CompactSpace (configs cap) := isCompact_iff_compactSpace.mp configs_compact
  rw [connectedComponentIn_eq_image hy]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem closed_locked (G : Network) : IsClosed {w | locked G w} := by
  classical
  unfold locked
  apply closed_all; intro i
  apply closed_all; intro j
  by_cases h : G i j
  · simp only [h,true_implies]
    exact isClosed_eq (dot_cont (continuous_apply i) (continuous_apply j)) continuous_const
  · simp [h]

theorem keep_slack {w : Packing} (hw : w ∈ configs cap) (f : ℝ → Packing)
    (h0 : f 0 = w) (hc : ContinuousAt f 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, i ≠ j → ¬link w i j → inner3 (f t i) (f t j) < cap := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  by_cases h : i ≠ j ∧ ¬link w i j
  · have he : inner3 (f 0 i) (f 0 j) < cap := by
      rw [h0]; exact lt_of_le_of_ne (hw.2 i j h.1) h.2
    have hd : Continuous (fun x : Packing => inner3 (x i) (x j)) :=
      dot_cont (continuous_apply i) (continuous_apply j)
    have cont : ContinuousAt (fun t => inner3 (f t i) (f t j)) 0 :=
      hd.continuousAt.comp hc
    exact (cont.eventually (gt_mem_nhds he)).mono (fun _ h' _ _ => h')
  · exact Eventually.of_forall (fun _ hij hne => False.elim (h ⟨hij,hne⟩))

theorem small_path {y w : Packing} (hw : w ∈ connectedComponentIn (configs cap) y)
    {f : ℝ → Packing} (h0 : f 0 = w) (hc : Regular f)
    (ok : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ configs cap) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ connectedComponentIn (configs cap) y := by
  obtain ⟨a,b,hab,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.and ok)
  have ht : ContinuousOn f (Ioo a b) := fun t h' => (h h').1.continuousWithinAt
  have hi : IsPreconnected (f '' Ioo a b) := isPreconnected_Ioo.image _ ht
  have hmem : w ∈ f '' Ioo a b := ⟨0,hab,h0⟩
  have sub : f '' Ioo a b ⊆ configs cap := by
    rintro _ ⟨t,ht',rfl⟩; exact (h ht').2
  rw [connectedComponentIn_eq hw]
  exact Filter.mem_of_superset (Ioo_mem_nhds hab.1 hab.2)
    (fun t ht' => hi.subset_connectedComponentIn hmem sub ⟨t,ht',rfl⟩)

open scoped Classical in
def pairs (w : Packing) : Finset (Label × Label) :=
  Finset.univ.filter fun p => link w p.1 p.2

theorem pair_iff (w : Packing) (i j : Label) : (i,j) ∈ pairs w ↔ link w i j := by
  classical
  simp [pairs]

theorem largest {S : Set Packing} (h : S.Nonempty) :
    ∃ w ∈ S, ∀ z ∈ S, locked (link w) z → ∀ i j, link w i j ↔ link z i j := by
  classical
  let A := pairs '' S
  have fin : A.Finite := Set.toFinite A
  obtain ⟨b,hb,high⟩ := Set.exists_max_image A Finset.card fin (h.image pairs)
  obtain ⟨w,hw,rfl⟩ := hb
  refine ⟨w,hw,?_⟩
  intro z hz hlock i j
  have sub : pairs w ⊆ pairs z := by
    rintro ⟨a,b⟩ hp
    exact (pair_iff _ _ _).mpr (hlock a b ((pair_iff _ _ _).mp hp))
  have le : (pairs z).card ≤ (pairs w).card :=
    high _ (mem_image_of_mem _ hz)
  rw [← pair_iff,← pair_iff,Finset.eq_of_subset_of_card_le sub le]

theorem choose_network {y : Packing} (hy : y ∈ configs cap) :
    ∃ (G : Network) (S : Set Packing), Level G S ∧ S ⊆ connectedComponentIn (configs cap) y := by
  let C := connectedComponentIn (configs cap) y
  obtain ⟨z,hz,high⟩ := largest (S:=C) ⟨y,mem_connectedComponentIn hy⟩
  let S := C ∩ {w | locked (link z) w}
  refine ⟨link z,S,⟨(compact_component hy).inter_right (closed_locked _),
    ⟨z,hz,fun _ _ h => h⟩,fun _ h => connectedComponentIn_subset _ _ h.1,
    fun w hw => high w hw.1 hw.2,?_⟩,inter_subset_left⟩
  intro w hw f h0 hc ok
  have tag := high w hw.1 hw.2
  have slack := keep_slack (connectedComponentIn_subset _ _ hw.1) f h0 hc.self_of_nhds
  have feas : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ configs cap := by
    filter_upwards [ok,slack] with t ht hs
    refine ⟨ht.1,?_⟩
    intro i j hij
    by_cases e : link w i j
    · exact le_of_eq (ht.2 i j ((tag i j).mpr e))
    · exact (hs i j hij e).le
  exact ((small_path hw.1 h0 hc feas).and ok).mono (fun _ h => ⟨h.1,h.2.2⟩)

variable {G : Network} {S : Set Packing}

theorem Level.symm (l : Level G S) {i j} (h : G i j) : G j i := by
  obtain ⟨w,hw⟩ := l.inhabited
  apply (l.exact_edges w hw _ _).mpr
  unfold link
  rw [swap_pair]
  exact (l.exact_edges w hw _ _).mp h

theorem Level.irrefl (l : Level G S) (i : Label) : ¬ G i i := by
  obtain ⟨w,hw⟩ := l.inhabited
  intro h
  have h1 := (l.exact_edges w hw _ _).mp h
  have h2 := (l.good hw).1 i
  unfold link cap at h1
  unfold sq3 at h2
  linarith

theorem Level.farthest_dot (l : Level G S) (a b : Label) :
    ∃ w ∈ S, ∀ z ∈ S, inner3 (z a) (z b) ≤ inner3 (w a) (w b) :=
  l.compact.exists_isMaxOn l.inhabited
    (dot_cont (continuous_apply a) (continuous_apply b)).continuousOn

end Tammes23.Example
