import ChordPair

/-! # Nearest-point projection on the full relaxed sublevel

A descent path to *any* nearest optimum puts all potential minimizers
in a common component. The collar then identifies the labeling, so
the quadratic lower bound can be applied without a prior choice.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Packing Label first22 GrowthFor Realization OptimalCore configs cap)
set_option maxHeartbeats 3000000
set_option maxRecDepth 7400

variable {c m : ℝ} {z y u w : Packing}

theorem height_range (h : Realization c z) : cap ≤ c+allowed ∧ c ≤ levelWide := by
  have hb := (cap_bounds h).2.2
  have b : budget≤allowed := by norm_num [budget,allowed]
  have a : 0≤budget := by norm_num [budget]
  constructor <;> linarith only [hb.1,hb.2,a,b]

theorem Nearest.tiny (h : Nearest c y u) (hz : Realization c z) (hx : Located (first22 z))
    (opt : OptimalCore c z) (hy : y ∈ configs cap) : err2 y u ≤ (4/10^6)^2 := by
  apply (h.short hz hx opt le_rfl hy).trans
  obtain ⟨_,le,hb,_⟩ := cap_bounds hz
  unfold budget at hb
  exact pow_le_pow_left₀ (by linarith only [le] : 0 ≤ 121000*(cap-c))
    (by linarith only [hb]) 2

theorem Nearest.unique (h : Nearest c y u) (k : Nearest c y w)
    (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (opt : OptimalCore c z) (hy : y ∈ configs cap) :
    u=w := by
  have joint : w ∈ connectedComponentIn (configs cap) u := by
    rw [← connectedComponentIn_eq (h.connected hz hx opt le_rfl hy)]
    exact k.connected hz hx opt le_rfl hy
  have p := pyramid hx (located_cosine hz)
  obtain ⟨a,ha,_,al⟩ := optimum_aligned opt h.1
  obtain ⟨s,rfl⟩ := assemble_surjective p (v:=⟨a,ha⟩) al
  obtain ⟨b,hb,_,bl⟩ := optimum_aligned opt k.1
  obtain ⟨t,rfl⟩ := assemble_surjective p (v:=⟨b,hb⟩) bl
  have same := ((persistence hz hx g p (cap_bounds hz).2.1 (height_range hz).1 s t).mp joint).1
  have hv : assemble p t=placed (first22 z) (moving p t.2.2) s.1.perm t.2.1.val := by
    rw [same];rfl
  have hu : assemble p s=placed (first22 z) (moving p s.2.2) s.1.perm s.2.1.val := rfl
  have le := k.2 _ h.1
  have short := h.tiny hz hx opt hy
  rw [hu,hv] at le ⊢
  rw [hu] at h short
  have gap := separation_estimate hx (located_cosine hz) (located_core hz)
    (cap_bounds hz).1 (height_range hz).2 ((homeo p).symm s.2.2).property
    ((homeo p).symm t.2.2).property s.2.1.property t.2.1.property h short
  apply zero_err2
  unfold moving at le ⊢
  linarith only [le,gap]

theorem nearest_unique (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (opt : OptimalCore c z) (hy : y ∈ configs cap) :
    ∃! w, Nearest c y w := by
  obtain ⟨w,h⟩ := nearest_exists hz opt hx y
  exact ⟨w,h,fun _ k => k.unique h hz hx g opt hy⟩

abbrev TopLevel := ↥(configs cap)

theorem graph_closed (c : ℝ) :
    IsClosed {p : TopLevel × ↥(configs c) | Nearest c p.1.val p.2.val} := by
  have eq : {p : TopLevel × ↥(configs c) | Nearest c p.1.val p.2.val} =
      ⋂ v : ↥(configs c), {p | err2 p.1.val p.2.val ≤ err2 p.1.val v.val} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    exact ⟨fun h v => h.2 v.val v.property,fun h => ⟨p.2.property,fun v hv => h ⟨v,hv⟩⟩⟩
  rw [eq]
  have a : Continuous (fun p : TopLevel × ↥(configs c) => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have b : Continuous (fun p : TopLevel × ↥(configs c) => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact isClosed_iInter fun v =>
    isClosed_le (err2_cont a b) (err2_cont a continuous_const)

theorem continuous_choice (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (opt : OptimalCore c z) :
    ∃ P : TopLevel → Packing, Continuous P ∧
      ∀ y, ∀ w, Nearest c y.val w ↔ w=P y := by
  letI : CompactSpace (configs c) := isCompact_iff_compactSpace.mp (optimal_compact hz opt hx)
  choose P hp using fun y : TopLevel => nearest_exists hz opt hx y.val
  let q : TopLevel → ↥(configs c) := fun y => ⟨P y,(hp y).1⟩
  have eq (y : TopLevel) (w : Packing) : Nearest c y.val w ↔ w=P y :=
    ⟨fun h => h.unique (hp y) hz hx g opt y.property,by rintro rfl;exact hp y⟩
  have cont : Continuous q := by
    apply continuous_iff_isClosed.mpr
    intro S hS
    have e : q ⁻¹' S = Prod.fst '' ({p : TopLevel × ↥(configs c) | Nearest c p.1.val p.2.val}
        ∩ (Prod.snd ⁻¹' S)) := by
      ext y
      constructor
      · intro hy
        exact ⟨(y,q y),⟨hp y,hy⟩,rfl⟩
      rintro ⟨⟨u,v⟩,⟨hv,hs⟩,rfl⟩
      have he : v=q u := Subtype.ext ((eq u v.val).mp hv)
      change q u ∈ S
      rw [← he]
      exact hs
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ ((graph_closed c).inter (hS.preimage continuous_snd))
  exact ⟨P,continuous_subtype_val.comp cont,eq⟩

end Tammes23.Chamber
