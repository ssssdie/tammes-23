import Orientation

/-! # A connected component is determined by a labeling and a sign

The classification is for the space of labeled points, with *no*
quotient by rotations. The convex interpolation here is in slack
coordinates; the corresponding spherical motion need not be geodesic.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Axis Label Packing Site)
open Finset
set_option maxHeartbeats 2300000

theorem simplex_connected (u v : Bary) : v ∈ connectedComponent u := by
  let I := Set.Icc (0:ℝ) 1
  let mix (t : ↥I) (i : Axis) := (1-t.val)*u.val i+t.val*v.val i
  have good (t : ↥I) : mix t ∈ simplex := by
    refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (u.property.1 _))
      (mul_nonneg t.property.1 (v.property.1 _)),?_⟩
    simp only [mix,sum_add_distrib,← mul_sum,u.property.2,v.property.2]
    ring
  let path (t : ↥I) : Bary := ⟨_,good t⟩
  have cp : Continuous path := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  let a : ↥I := ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  let b : ↥I := ⟨1,Set.right_mem_Icc.mpr zero_le_one⟩
  have sta : path a=u := by apply Subtype.ext;funext i;simp [path,mix,a]
  have fin : path b=v := by apply Subtype.ext;funext i;simp [path,mix,b]
  haveI : PreconnectedSpace (↥I) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  rw [← sta,← fin]
  exact cp.mapsTo_connectedComponent a (by rw [PreconnectedSpace.connectedComponent_eq_univ];trivial)

theorem coordinates_of_component (s t : Parameters) :
    t ∈ connectedComponent s ↔ s.1=t.1 ∧ orientation s.2.1=orientation t.2.1 := by
  constructor
  · intro h
    have pr : Continuous (fun p : Parameters => p.2.1) := continuous_snd.fst
    exact ⟨isPreconnected_connectedComponent.constant continuous_fst.continuousOn
      mem_connectedComponent h,fixed_orientation (pr.mapsTo_connectedComponent _ h)⟩
  · rcases s with ⟨a,R,u⟩
    rcases t with ⟨b,Q,v⟩
    rintro ⟨he,hs⟩
    change a=b at he
    subst b
    have cf : Continuous (fun U : OGroup => ((a,U,u) : Parameters)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have cg : Continuous (fun w : Bary => ((a,Q,w) : Parameters)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have first : (a,Q,u) ∈ connectedComponent ((a,R,u) : Parameters) :=
      cf.mapsTo_connectedComponent R (same_orientation hs)
    rw [connectedComponent_eq first]
    exact cg.mapsTo_connectedComponent u (simplex_connected u v)

def central : Bary := ⟨fun _ => 1/3,fun _ => by norm_num,by norm_num [Fin.sum_univ_three]⟩

def sample (p : Indexing × Bool) : Parameters := (p.1,sampleFrame p.2,central)

theorem sample_distinct (p q : Indexing × Bool) :
    sample p ∈ connectedComponent (sample q) → p=q := by
  intro h
  obtain ⟨hl,hs⟩ := (coordinates_of_component _ _).mp h
  change q.1=p.1 at hl
  refine Prod.ext hl.symm ?_
  change orientation (sampleFrame q.2)=orientation (sampleFrame p.2) at hs
  rw [sample_sign,sample_sign] at hs
  cases a : p.2 <;> cases b : q.2
  · rfl
  · norm_num [a,b] at hs
  · norm_num [a,b] at hs
  · rfl

theorem sample_covers (s : Parameters) : ∃ p, sample p ∈ connectedComponent s := by
  rcases two_signs s.2.1 with h|h
  · refine ⟨(s.1,false),(coordinates_of_component _ _).mpr ⟨rfl,?_⟩⟩
    simp [sample,h,sample_sign]
  · refine ⟨(s.1,true),(coordinates_of_component _ _).mpr ⟨rfl,?_⟩⟩
    simp [sample,h,sample_sign]

theorem classify {Y : Type} [TopologicalSpace Y] (f : Parameters ≃ₜ Y) :
    Nonempty ((Indexing × Bool) ≃ ConnectedComponents Y) := by
  let g := fun p => ConnectedComponents.mk (f (sample p))
  have hi : Function.Injective g := by
    intro p q h
    have hm := ConnectedComponents.coe_eq_coe'.mp h
    apply sample_distinct
    simpa only [Homeomorph.symm_apply_apply] using f.symm.continuous.mapsTo_connectedComponent _ hm
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe y
    obtain ⟨s,rfl⟩ := f.surjective z
    obtain ⟨p,hp⟩ := sample_covers s
    exact ⟨p,ConnectedComponents.coe_eq_coe'.mpr (f.continuous.mapsTo_connectedComponent s hp)⟩
  exact ⟨Equiv.ofBijective _ ⟨hi,hs⟩⟩

end Tammes23.Chamber
