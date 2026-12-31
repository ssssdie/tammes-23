import Carriers

/-! # Four one-site bounds in the integer units of the proof files

Wall and disk are always available. The two reverse inequalities are
available only after establishing the corresponding mark. The zero
bound allows a harmless enclosure, e.g. a reset to an axis-aligned box.
-/

noncomputable section
namespace Tammes23.Tree
open Grid
open Example (Free Planar)
set_option maxHeartbeats 2000000

def ratio : ℤ := Mesh.M^2 / Mesh.S
def wallUpper : Wall := ⟨(Mesh.M,0),-(Mesh.W+1)*ratio⟩
def diskPlane (z : Pt) : Wall := ⟨(2*z.1,2*z.2),-zz z z-(Mesh.R2+1)⟩
def wallLower : Wall := ⟨(-Mesh.M,0),Mesh.W*ratio⟩
def secant (l u : Pt) : Wall := ⟨(-(l.1+u.1),-(l.2+u.2)),Mesh.R2+zz l u⟩
def blank : Wall := ⟨(0,0),0⟩

inductive Available (A : State) (i : Free) : Wall → Prop
  | upper : Available A i wallUpper
  | disk (z : Pt) : Available A i (diskPlane z)
  | lower (h : (i,.wall) ∈ A.tags) : Available A i wallLower
  | arc (h : (i,.upper) ∈ A.tags ∨ (i,.lower) ∈ A.tags) :
      Available A i (secant (A.box i).lo (A.box i).hi)
  | zero : Available A i blank

theorem full_wall_lo : (Mesh.W:ℝ)/Mesh.S < Mesh.cPlus/Mesh.sigma := by
  rw [div_lt_div_iff₀ Mesh.sr_pos Mesh.sigma_pos]
  have hh := Mesh.sigma_sq
  norm_num [Mesh.M,Mesh.S,Mesh.W,Mesh.cPlus] at hh ⊢
  nlinarith [Mesh.sigma_pos]

theorem mul_ratio (z : ℝ) : scale * (z/Mesh.S) = z*(ratio:ℝ) := by
  norm_num [ratio,scale,Mesh.M,Mesh.S]
  ring

theorem upper_valid {x : P} (hd : Mesh.Domain x) : value wallUpper x ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left (hd.2.trans Mesh.wall_hi.le) scale_pos.le
  rw [mul_ratio] at h
  simp only [wallUpper,value,level,form,normal,Int.cast_zero,Int.cast_mul,Int.cast_neg,
    Int.cast_add,Int.cast_one,mul_zero,zero_mul,add_zero]
  unfold scale at h
  linarith only [h]

theorem lower_valid {x : P} (hd : OnMark .wall x) : value wallLower x ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left (full_wall_lo.le.trans_eq
    (show Mesh.cPlus/Mesh.sigma = x.1 from Eq.symm hd)) scale_pos.le
  rw [mul_ratio] at h
  simp only [wallLower,value,level,form,normal,Int.cast_zero,Int.cast_mul,Int.cast_neg,
    mul_zero,zero_mul,add_zero]
  unfold scale at h
  linarith only [h]

theorem scaled_rad (x : P) : rad (Mesh.scaled x) = scale*rad x := by
  simp only [Mesh.scaled,rad,scale];ring

theorem disk_valid {x : P} (hd : Mesh.Domain x) (z : Pt) : value (diskPlane z) x ≤ 0 := by
  have hb : rad (Mesh.scaled x) ≤ (Mesh.R2:ℝ)+1 := by
    rw [scaled_rad]
    exact (mul_le_mul_of_nonneg_left hd.1 scale_pos.le).trans Mesh.radius_hi.le
  have h := tangent_test (z:=Mesh.raw z) hb
  simp only [diskPlane,value,level,form,normal,zz,Int.cast_mul,Int.cast_add,Int.cast_sub,
    Int.cast_neg,Int.cast_ofNat,Int.cast_one,Mesh.scaled,Mesh.raw,rad] at h ⊢
  linarith only [h]

theorem secant_valid {l u : Pt} {x : P} (hx : InBox (pt l) (pt u) x)
    (hr : rad x = Mesh.radius^2) : value (secant l u) x ≤ 0 := by
  have hs : InBox (Mesh.raw l) (Mesh.raw u) (Mesh.scaled x) := by
    obtain ⟨ha,hb,hc,hd⟩ := hx
    simp only [pt,liftPt,div_le_iff₀ Mesh.mr_pos,le_div_iff₀ Mesh.mr_pos] at ha hb hc hd
    simp only [InBox,Mesh.raw,Mesh.scaled]
    exact ⟨by rwa [mul_comm],by rwa [mul_comm],by rwa [mul_comm],by rwa [mul_comm]⟩
  have hh : rad (Mesh.scaled x) = scale * Mesh.radius^2 := by rw [scaled_rad,hr]
  have h := circle_reverse hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hh
  simp only [secant,value,normal,level,form,zz,Int.cast_mul,Int.cast_add,Int.cast_neg,
    Mesh.scaled,Mesh.raw,scale] at h ⊢
  linarith only [h,Mesh.radius_lo]

variable {A : State} {i : Free} {p : Free → P} {w : Wall}

theorem available_valid (ok : Checked A) (hp : Planar p) (hs : Fits A p)
    (hw : Available A i w) : value w (p i) ≤ 0 := by
  cases hw with
  | upper => exact upper_valid (hp.1 _)
  | disk z => exact disk_valid (hp.1 _) z
  | lower h => exact lower_valid (hs.2 i .wall h)
  | arc h =>
    apply secant_valid (inside_box (ok i) (hs.1 i))
    rcases h with h|h
    · exact (hs.2 i .upper h).1.1
    · exact (hs.2 i .lower h).1.1
  | zero => simp [value,blank,form,level,normal]

def Justified (A : State) (i : Free) (s : Sheet) :=
  (∃ w, Available A i w ∧ Each (A.box i) fun v => entry s v ≤ test w v) ∨
  (∃ j, i ≠ j ∧ ∃ rev, PairTest (A.box i) (A.box j) rev s)

theorem justified_valid (ok : Checked A) (hp : Planar p) (hs : Fits A p)
    {s : Sheet} (h : Justified A i s) :
    ∃ g, ConcaveScore g ∧ LowerAt (A.box i) s g ∧ g (p i) ≤ 0 := by
  rcases h with ⟨w,hw,h⟩|⟨j,hj,_,h⟩
  · refine ⟨value w,affine_concave _ _,?_,available_valid ok hp hs hw⟩
    intro v hv
    rw [value_at]
    exact_mod_cast h.on hv
  · exact pair_estimate (ok j) (hs.1 j) (hp.1 j) (hp.2.1 i j hj) h

end Tammes23.Tree
