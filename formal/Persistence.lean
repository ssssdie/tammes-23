import LabelRecovery

/-! # Persistence of all the exhibited components, without the forest

A connected set containing two exact packings must preserve the labels
at the second packing by rigidity at equality. Its handedness is also
fixed, because the volume of a specified triple cannot go through zero.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Label Packing first22 chosen error configs act frames Frame isometry
  Order23 GrowthFor Realization configs_mono)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

variable {X : Site → V} {z y : Packing} {c m : ℝ} {s t : Parameters}

theorem component_map (h : Core X c) (p : Pyramid X c)
    (ht : t ∈ connectedComponent s) :
    assemble p t ∈ connectedComponentIn (configs c) (assemble p s) := by
  have pc := (isPreconnected_connectedComponent (x:=s)).image
    (assemble p) (assemble_continuous p).continuousOn
  have sub : assemble p '' connectedComponent s ⊆ configs c := by
    rintro _ ⟨u,_,rfl⟩
    exact assemble_feasible h p u
  exact pc.subset_connectedComponentIn (Set.mem_image_of_mem _ mem_connectedComponent) sub
    (Set.mem_image_of_mem _ ht)

theorem sign_unchanged {S : Set Packing} (hs : IsPreconnected S)
    (hx : Located X) (p : Pyramid X c)
    (ha : assemble p s ∈ S) (hb : assemble p t ∈ S) (eq : s.1=t.1)
    (nz : ∀ w ∈ S, detX (chosen (order s.1) w) ≠ 0) :
    orientation s.2.1=orientation t.2.1 := by
  let d := fun w => detX (chosen (order s.1) w)
  have pos := located_positive hx
  have bad {u v : Packing} (hu : u ∈ S) (hv : v ∈ S) (a : d u≤0) (b : 0≤d v) : False := by
    obtain ⟨w,hw,e⟩ := hs.intermediate_value₂ hu hv (det_cont (order s.1)).continuousOn
      (continuousOn_const (c:=(0:ℝ))) a b
    exact nz w hw e
  have a : d (assemble p s)=orientation s.2.1*detX X := assembled_sign p s
  have b : d (assemble p t)=orientation t.2.1*detX X := by
    unfold d
    rw [eq,assembled_sign]
  rcases two_signs s.2.1 with u|u <;> rcases two_signs t.2.1 with v|v
  · exact u.trans v.symm
  · rw [u,one_mul] at a
    rw [v,neg_one_mul] at b
    exact (bad hb ha (b.trans_le (neg_nonpos.mpr pos.le)) (pos.le.trans_eq a.symm)).elim
  · rw [v,one_mul] at b
    rw [u,neg_one_mul] at a
    exact (bad ha hb (a.trans_le (neg_nonpos.mpr pos.le)) (pos.le.trans_eq b.symm)).elim
  · exact u.trans v.symm

theorem no_merger (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (p : Pyramid (first22 z) c)
    (ht : assemble p t ∈ connectedComponentIn (configs (c+allowed)) (assemble p s)) :
    t ∈ connectedComponent s := by
  have core := located_core hz
  have hs := assemble_feasible core p s
  have start := aligned_zero (a:=s.1) (assembled_aligned p s)
  have le : c≤c+allowed := le_add_of_nonneg_right (by norm_num [allowed])
  have first := mem_connectedComponentIn (configs_mono le hs)
  have tube := fun w hw => collar hz g isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) first start (w:=w) hw
  have align := ((tube _ ht).2 c (assemble_feasible core p t)).2.2 le_rfl
  obtain ⟨v,hv⟩ := aligned_of_core (assemble_feasible core p t) align
  have labels := labels_agree core p (a:=s.1) (b:=t.1)
    (u:=v) (v:=(homeo p).symm t.2.2) hv (assembled_aligned p t)
  exact (coordinates_of_component _ _).mpr ⟨labels,
    sign_unchanged isPreconnected_connectedComponentIn hx p first ht labels
      (fun w hw => not_flat hx (tube w hw).1)⟩

theorem persistence (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (p : Pyramid (first22 z) c)
    (lo : c≤m) (hi : m≤c+allowed) (s t : Parameters) :
    assemble p t ∈ connectedComponentIn (configs m) (assemble p s) ↔
      s.1=t.1 ∧ orientation s.2.1=orientation t.2.1 := by
  rw [← coordinates_of_component]
  exact ⟨fun h => no_merger hz hx g p (connectedComponentIn_mono _ (configs_mono hi) h),
    fun h => connectedComponentIn_mono _ (configs_mono lo) (component_map (located_core hz) p h)⟩

theorem graph_in_each (h : Core X c) (p : Pyramid X c) (s : Parameters) {k : Mask}
    (hk : k ∈ patterns) :
    ∃ y ∈ connectedComponentIn (configs c) (assemble p s), IsGraph y c k := by
  obtain ⟨u,hu⟩ := all_zeros hk
  let t : Parameters := (s.1,s.2.1,u)
  have ht := (coordinates_of_component s t).mpr ⟨rfl,rfl⟩
  refine ⟨_,component_map h p ht,?_⟩
  have hg := actual_graph h p ((homeo p).symm u) (y:=assemble p t) (assembled_aligned p t)
  have eq : coords p ((homeo p).symm u)=u := (homeo p).apply_symm_apply u
  rwa [eq,hu] at hg

end Tammes23.Chamber
