import Persistence

/-! # Removing the sign coordinate in a single component -/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Packing first22 chosen error configs act frames Frame isometry
  Order23 GrowthFor Realization configs_mono)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

def proper : Set OGroup := {R | orientation R=1}
abbrev SOGroup := ↥proper

def switchFrame (r : Bool) (R : OGroup) : OGroup :=
  ⟨fun i => act (Tree.mirror r) (R.val i),by
    intro i j
    rw [isometry (Tree.mirror_mem r)]
    exact R.property _ _⟩

theorem switch_involutive (r : Bool) (R : OGroup) : switchFrame r (switchFrame r R)=R := by
  apply Subtype.ext
  funext i
  change act (Tree.mirror r) (act (Tree.mirror r) (R.val i))=R.val i
  cases r <;> simp [Tree.mirror_action]

theorem switch_cont (r : Bool) : Continuous (switchFrame r) :=
  (continuous_pi (fun i => Example.act_cont continuous_const
    ((continuous_apply i).comp continuous_subtype_val))).subtype_mk _

theorem switch_sign (r : Bool) (R : OGroup) :
    orientation (switchFrame r R) = orientation (sampleFrame r)*orientation R :=
  vol_action _ _ _ _

def onePiece (k : Indexing × Bool) (a : SOGroup × Bary) : Parameters :=
  (k.1,switchFrame k.2 a.1.val,a.2)

theorem piece_cont (k : Indexing × Bool) : Continuous (onePiece k) :=
  continuous_const.prodMk (((switch_cont k.2).comp
    (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

theorem piece_injective (k : Indexing × Bool) : Function.Injective (onePiece k) := by
  intro a b he
  have hr := congrArg (fun s : Parameters => s.2.1) he
  have hh := congrArg (switchFrame k.2) hr
  change switchFrame k.2 (switchFrame k.2 a.1.val)=switchFrame k.2 (switchFrame k.2 b.1.val) at hh
  rw [switch_involutive,switch_involutive] at hh
  exact Prod.ext (Subtype.ext hh) (congrArg (fun s : Parameters => s.2.2) he)

theorem piece_member (k : Indexing × Bool) (a : SOGroup × Bary) :
    onePiece k a ∈ connectedComponent (sample k) := by
  refine (coordinates_of_component _ _).mpr ⟨rfl,?_⟩
  have he : orientation a.1.val=1 := a.1.property
  change orientation (sampleFrame k.2)=orientation (switchFrame k.2 a.1.val)
  rw [switch_sign,he,mul_one]

theorem piece_covers {k : Indexing × Bool} {s : Parameters}
    (h : s ∈ connectedComponent (sample k)) : ∃ a, onePiece k a=s := by
  obtain ⟨hl,ho⟩ := (coordinates_of_component _ _).mp h
  have he : switchFrame k.2 s.2.1 ∈ proper := by
    change orientation (sampleFrame k.2)=orientation s.2.1 at ho
    change orientation _=1
    rw [switch_sign,ho,← sq]
    exact frame_det s.2.1.property
  exact ⟨(⟨_,he⟩,s.2.2),Prod.ext hl (Prod.ext (switch_involutive _ _) rfl)⟩

theorem proper_compact : IsCompact proper := by
  letI : CompactSpace OGroup := isCompact_iff_compactSpace.mp Example.frames_compact
  exact (isClosed_eq orientation_cont (continuous_const (y:=(1:ℝ)))).isCompact

variable {z : Packing} {c : ℝ}

theorem whole_piece (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (p : Pyramid (first22 z) c)
    (k : Indexing × Bool) {y : Packing}
    (hy : y ∈ connectedComponentIn (configs c) (assemble p (sample k))) :
    ∃ a, assemble p (onePiece k a)=y := by
  have core := located_core hz
  have feasible := connectedComponentIn_subset _ _ hy
  have start := aligned_zero (a:=(sample k).1) (assembled_aligned p (sample k))
  have le : c≤c+allowed := le_add_of_nonneg_right (by norm_num [allowed])
  have tube := collar hz g isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (configs_mono le))
    (mem_connectedComponentIn (assemble_feasible core p (sample k))) start hy
  obtain ⟨v,alignment⟩ := aligned_of_core feasible ((tube.2 c feasible).2.2 le_rfl)
  obtain ⟨s,rfl⟩ := assemble_surjective p (v:=v) alignment
  have hs := no_merger hz hx g p (connectedComponentIn_mono _ (configs_mono le) hy)
  obtain ⟨a,rfl⟩ := piece_covers hs
  exact ⟨a,rfl⟩

theorem piece_homeo (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (p : Pyramid (first22 z) c)
    (k : Indexing × Bool) : Nonempty ((SOGroup × Bary) ≃ₜ
      (connectedComponentIn (configs c) (assemble p (sample k)))) := by
  letI : CompactSpace SOGroup := isCompact_iff_compactSpace.mp proper_compact
  letI : CompactSpace (chamber (first22 z) c) :=
    isCompact_iff_compactSpace.mp (chamber_compact _ _)
  letI : CompactSpace Bary := (homeo p).compactSpace
  let f (a : SOGroup × Bary) : connectedComponentIn (configs c) (assemble p (sample k)) :=
    ⟨_,component_map (located_core hz) p (piece_member k a)⟩
  have inj : Function.Injective f := fun _ _ he => piece_injective k
    (placement_unique (located_core hz) p (congrArg Subtype.val he))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨a,ha⟩ := whole_piece hz hx g p k y.property
    exact ⟨a,Subtype.ext ha⟩
  have cnt : Continuous f := ((assemble_continuous p).comp (piece_cont k)).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨inj,surj⟩) cnt⟩

end Tammes23.Chamber
