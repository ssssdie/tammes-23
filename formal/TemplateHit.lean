import TemplateMap

/-! # A local leaf places the formal packing inside the barrier

These are the exact four integer corner comparisons in the checker.
The second anchor, when present, is on the circle of the relaxed
threshold. Reflection can be absorbed into the normalizing frame.
-/

noncomputable section
namespace Tammes23.Example
open Grid Finset
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

def eastPt : Pt := (669273191,0)
def east : V := (Mesh.sigma,0,Mesh.cPlus)
def Hit : Mark → V → Prop
  | none, y => y = (0,0,1)
  | some p, y => (p=eastPt ∧ y=east) ∨
      ∃ s : P, ∃ l u : Pt, y = stereo s ∧ InBox (liftPt Mesh.M l) (liftPt Mesh.M u) s ∧
        dist2 p l ≤ 3600^2 ∧ dist2 p (l.1,u.2) ≤ 3600^2 ∧
        dist2 p (u.1,l.2) ≤ 3600^2 ∧ dist2 p u ≤ 3600^2

theorem east_chart : stereo (Mesh.radius,0) = east := by
  have hu : inner3 east east = 1 := by
    simp only [east,inner3]; nlinarith [Mesh.sigma_sq]
  have pr : project east = (Mesh.radius,0) := by
    simp [project,east,Mesh.anchor_ratio]
  rw [← pr]
  exact stereo_project east hu Mesh.threshold_lt

theorem east_distance : dsq (Mesh.radius,0) (liftPt Mesh.M eastPt) ≤
    (3600/(Mesh.M:ℝ))^2 := by
  have ha : 669273190 ≤ Mesh.radius*(Mesh.M:ℝ) := by
    have h := Mesh.radius_sq
    have hp := Mesh.radius_pos
    norm_num [Mesh.M,Mesh.cPlus] at h ⊢
    nlinarith
  have hb := Mesh.arc_thresholds.1
  norm_num [Mesh.M,Mesh.arcA] at ha hb
  norm_num [dsq,liftPt,Mesh.M,eastPt]
  nlinarith

theorem hit_est {m : Mark} {v : V} (hh : Hit m v) :
    chord (ray m) v ≤ (7200/2^28)^2 := by
  cases m with
  | none =>
    change v = (0,0,1) at hh
    rw [hh,ray_none]
    norm_num [chord]
  | some p =>
    rw [ray_chart]
    have hh' : ∃ s : P, v = stereo s ∧
        dsq s (liftPt Mesh.M p) ≤ (3600/(Mesh.M:ℝ))^2 := by
      rcases hh with ⟨rfl,rfl⟩|⟨s,l,u,hv,box,a,b,c,d⟩
      · exact ⟨(Mesh.radius,0),east_chart.symm,east_distance⟩
      · exact ⟨s,hv,Mesh.corners_close box (Mesh.grid_corner a) (Mesh.grid_corner b)
          (Mesh.grid_corner c) (Mesh.grid_corner d)⟩
    obtain ⟨s,rfl,hs⟩ := hh'
    have symm (x y : V) : chord x y = chord y x := by unfold chord; ring
    rw [symm]
    refine (chord_bound _ _).trans ?_
    norm_num [Mesh.M] at hs ⊢
    linarith only [hs]

def composed (R Q : Frame) : Frame := fun i => act R (Q i)

theorem composed_mem {R Q : Frame} (hr : R ∈ frames) (hq : Q ∈ frames) :
    composed R Q ∈ frames := by
  intro i j
  unfold composed
  rw [isometry hr]
  exact hq i j

theorem composed_act (R Q : Frame) (y : V) : act (composed R Q) y = act R (act Q y) := by
  ext <;> simp only [composed,act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_add,Prod.snd_add] <;> ring

theorem chord_invariant {R : Frame} (hr : R ∈ frames) (x y : V) :
    chord (act R x) (act R y) = chord x y := by
  have id (a b : V) : chord a b = inner3 a a + inner3 b b - 2*inner3 a b := by
    unfold chord inner3;ring
  rw [id,id,isometry hr,isometry hr,isometry hr]

theorem bridge (x y z : V) :
    chord x z ≤ 2001*chord x y + (2001/2000)*chord y z := by
  have h (a b c : ℝ) : (a-c)^2 ≤ 2001*(a-b)^2 + (2001/2000)*(b-c)^2 := by
    linarith only [sq_nonneg (2000*(a-b)-(b-c))]
  unfold chord
  linarith only [h x.1 y.1 z.1,h x.2.1 y.2.1 z.2.1,h x.2.2 y.2.2 z.2.2]

theorem leaf_est {f : ChartData} (hf : f ∈ targetFrames) {x : Site → V}
    (box : ∀ j, |diff (flat x) j| ≤ 10^15) {y : Site → V}
    (hits : ∀ i, Hit (labelAt f i) (y i)) :
    Radius x (orient (liftFrame f) y) ≤ 123/10^6 := by
  let err (i : Site) := chord (x i) (act (liftFrame f) (y i))
  have hn : err f.north ≤ 3*(7/10^9)^2 := by
    have ha := hits f.north
    have hz := (all_frames f hf).2.1
    rw [hz] at ha
    have he : y f.north = ray (labelAt f f.north) := by rw [hz,ray_none]; exact ha
    unfold err
    rw [he]
    exact map_chord hf box _
  have h (i : Site) : err i ≤ (26836/10^9)^2 := by
    apply (bridge (x i) (act (liftFrame f) (ray (labelAt f i))) _).trans
    rw [chord_invariant (lift_mem hf)]
    linarith only [map_chord hf box i,hit_est (hits i)]
  have total := sum_le_sum (s:=univ.erase f.north) fun i _ => h i
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul] at total
  have card : Fintype.card Site = 22 := by simp [Site]
  rw [card] at total
  norm_num at total
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  change ∑ i, err i ≤ _
  linarith only [total,hn]

def Matched (y : Packing) (π : Order23) :=
  ∃ f ∈ targetFrames, ∃ Q ∈ frames,
    ∀ i, Hit (labelAt f i) (orient Q (chosen π y) i)

theorem matched_seed {S : Set Packing} {y : Packing} (hy : y ∈ S) {π : Order23}
    {x : Site → V} (box : ∀ j, |diff (flat x) j| ≤ 10^15) (hm : Matched y π) :
    Seeded x π S := by
  obtain ⟨f,hf,Q,hQ,hits⟩ := hm
  have he : orient (composed (liftFrame f) Q) (chosen π y) =
      orient (liftFrame f) (orient Q (chosen π y)) := funext fun _ => composed_act _ _ _
  refine ⟨y,hy,_,composed_mem (lift_mem hf) hQ,?_⟩
  unfold cost
  rw [he]
  exact leaf_est hf box hits

end Tammes23.Example
