import Projection

/-! # Equivariant strong deformation on all intermediate sublevels

We give a single continuous homotopy, with an explicit bound valid
at every time and every intermediate threshold. The formal constants
are deliberately weaker than the sharp estimates in the article.
-/

noncomputable section
namespace Tammes23.Chamber
open Finset Set Filter
open scoped Topology
open Example (Site Packing Label Frame frames act Order23 present isometry first22
  GrowthFor Realization OptimalCore configs cap configs_mono)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900

variable {c m : ℝ} {z y u : Packing} {R : Frame}

theorem move_feasible (hr : R ∈ frames) (ρ : Order23)
    (hy : y ∈ configs m) : present R ρ y ∈ configs m := by
  refine ⟨?_,?_⟩
  · intro i
    rw [sq3,present,isometry hr]
    exact hy.1 _
  intro i j ne
  rw [present,present,isometry hr]
  exact hy.2 _ _ (ρ.injective.ne ne)

theorem move_cost (hr : R ∈ frames) (ρ : Order23) (y u : Packing) :
    err2 (present R ρ y) (present R ρ u)=err2 y u := by
  simp only [err2,present,Example.chord_invariant hr]
  exact Equiv.sum_comp ρ (fun i => chord (y i) (u i))

theorem move_nearest (hr : R ∈ frames) (ρ : Order23) (h : Nearest c y u) :
    Nearest c (present R ρ y) (present R ρ u) := by
  refine ⟨move_feasible hr ρ h.1,?_⟩
  intro v hv
  have le := h.2 _ (move_feasible (transpose_mem hr) ρ.symm hv)
  rw [← move_cost hr ρ y (present (transpose R) ρ.symm v)] at le
  have eq : present R ρ (present (transpose R) ρ.symm v)=v := by
    funext i
    simp only [present,Equiv.symm_apply_apply,redo hr]
  rw [eq] at le
  rw [move_cost hr]
  exact le

theorem step_equivariant (hr : R ∈ frames) (x a : V) (t : ℝ) :
    step t (act R x) (act R a) = act R (step t x a) := by
  have e : blend t (act R x) (act R a) = act R (blend t x a) := by
    ext <;> simp only [act,blend,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      <;> ring
  unfold step unitize
  rw [e,len_rot hr]
  ext <;> simp only [act,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> ring

def presentTop (hr : R ∈ frames) (ρ : Order23) (y : TopLevel) : TopLevel :=
  ⟨_,move_feasible hr ρ y.property⟩

def homotopy (P : TopLevel → Packing) (p : TopLevel × Time) :=
  returnPath p.1.val (P p.1) p.2.val

def beginTime : Time := ⟨0,le_rfl,zero_le_one⟩
def endTime : Time := ⟨1,zero_le_one,le_rfl⟩

structure Deformation (c : ℝ) (P : TopLevel → Packing) : Prop where
  continuous : Continuous P
  unique : ∀ y, ∀ w, Nearest c y.val w ↔ w=P y
  short : ∀ y, ∀ m ≤ cap, y.val ∈ configs m → err2 y.val (P y) ≤ (121000*(m-c))^2
  joint : Continuous (homotopy P)
  start : ∀ y, homotopy P (y,beginTime)=y.val
  finish : ∀ y, homotopy P (y,endTime)=P y
  fixed : ∀ y, y.val ∈ configs c → ∀ t, homotopy P (y,t)=y.val
  equivariant : ∀ {R : Frame} (hr : R ∈ frames) (ρ : Order23) (y : TopLevel) (t : Time),
    homotopy P (presentTop hr ρ y,t)=present R ρ (homotopy P (y,t))
  bound : ∀ y, ∀ m ≤ cap, y.val ∈ configs m → ∀ t : Time,
    homotopy P (y,t) ∈ configs (level c m t.val)

theorem deformation (hz : Realization c z) (hx : Located (first22 z))
    (g : GrowthFor (first22 z) c) (opt : OptimalCore c z) :
    ∃ P, Deformation c P := by
  obtain ⟨P,cont,eq⟩ := continuous_choice hz hx g opt
  have n (y : TopLevel) : Nearest c y.val (P y) := (eq y _).mpr rfl
  have gap := (cap_bounds hz).2.2.1
  have close (y : TopLevel) : err2 y.val (P y) ≤ 1/100 :=
    (return_error (sub_nonneg.mpr (cap_bounds hz).2.1) gap
      ((n y).short hz hx opt le_rfl y.property)).1
  refine ⟨P,cont,eq,fun y _ hi hy => (n y).short hz hx opt hi hy,?_,
    fun y => return_start y.property _,fun y => return_end (n y).1 _,?_,?_,?_⟩
  · have a : Continuous (fun p : TopLevel × Time => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have b : Continuous (fun p : TopLevel × Time => P p.1) := cont.comp continuous_fst
    exact continuous_pi fun i => step_cont ((continuous_apply i).comp a)
      ((continuous_apply i).comp b) (continuous_subtype_val.comp continuous_snd)
      (fun p => blend_pos p.1.property (n p.1).1 (close p.1) p.2 i)
  · intro y hy t
    have he : y.val=P y := (eq y y.val).mp ⟨hy,fun u _ => by
      simpa [err2,chord] using err2_nonneg y.val u⟩
    change returnPath y.val (P y) t.val=y.val
    rw [← he,return_fixed hy]
  · intro R hr ρ y t
    have he : present R ρ (P y)=P (presentTop hr ρ y) :=
      (eq _ _).mp (move_nearest hr ρ (n y))
    change returnPath (present R ρ y.val) (P (presentTop hr ρ y)) t.val=_
    rw [← he]
    funext i
    exact step_equivariant hr _ _ _
  intro y m hi h t
  exact return_bound h (n y).1 (opt.2.1 m _ h) (by linarith only [hi,gap])
    ((n y).short hz hx opt hi h) t

theorem Deformation.preserves {P : TopLevel → Packing} (h : Deformation c P)
    {y : TopLevel} (lo : c≤m) (hi : m≤cap) (hy : y.val ∈ configs m) (t : Time) :
    homotopy P (y,t) ∈ configs m :=
  configs_mono (level_le lo t.property.1) (h.bound y m hi hy t)

theorem Deformation.improves {P : TopLevel → Packing} (h : Deformation c P)
    {y : TopLevel} (lo : c<m) (hi : m≤cap) (hy : y.val ∈ configs m)
    {U : Set Packing} (neigh : U ∈ 𝓝 y.val) : ∃ v ∈ U, ∃ a < m, v ∈ configs a := by
  let f : Time → Packing := fun t => homotopy P (y,t)
  have hc : Continuous f := h.joint.comp (continuous_const.prodMk continuous_id)
  have hu : f ⁻¹' U ∈ 𝓝 beginTime := hc.continuousAt.preimage_mem_nhds (by
    change U ∈ 𝓝 (homotopy P (y,beginTime));rwa [h.start])
  obtain ⟨V,hv,h0,hv'⟩ := mem_nhds_iff.mp hu
  obtain ⟨W,hw,he⟩ := isOpen_induced_iff.mp h0
  have hw0 : (0:ℝ) ∈ W := by rw [← he] at hv';exact hv'
  obtain ⟨t,ht,ht'⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hw0)) (Ioc_mem_nhdsGT zero_lt_one))
  let s : Time := ⟨t,ht'.1.le,ht'.2⟩
  have hs : s ∈ V := by rw [← he];exact ht
  exact ⟨f s,hv hs,_,level_strict lo ht'.1,h.bound y m hi hy s⟩

end Tammes23.Chamber
