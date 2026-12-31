import Balls

/-! # A two-sided action of orthogonal frames

This proof uses dot products only. In particular the argument includes
orientation-reversing isometries and does not pick a continuous system of
representatives for unlabeled congruence classes.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Frame Axis frames act isometry Site standard standard_mem act_standard
  axes basis_read dot_subR swap_pair)
set_option maxHeartbeats 2000000

abbrev OGroup := ↥frames

def transpose (R : Frame) := axes (R 0) (R 1) (R 2)

theorem transposed (R : Frame) (x y : V) :
    inner3 (act R x) y = inner3 x (act (transpose R) y) := by
  rw [Example.expand_left,transpose,basis_read]
  rfl

theorem frame_det {R : Frame} (h : R ∈ frames) :
    vol (R 0) (R 1) (R 2) ^2 = 1 := by
  rw [vol,← Example.triple]
  have hh := Example.gram_three (R 0) (R 1) (R 2)
  change ∀ i j, inner3 (R i) (R j) = if i=j then 1 else 0 at h
  simp only [sq3,h] at hh
  norm_num [show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide] at hh
  rcases hh with he|he <;> rw [he] <;> norm_num

theorem span {R : Frame} (h : R ∈ frames) {v : V} (hv : ∀ i, inner3 (R i) v=0) :
    v=0 := by
  have he : vol (R 0) (R 1) (R 2) ≠ 0 := by intro eq; have hh:=frame_det h; rw [eq] at hh;norm_num at hh
  have eq := frame_identity (R 0) (R 1) (R 2) v v
  rw [hv,hv,hv,zero_mul,zero_mul,zero_mul,zero_add,zero_add] at eq
  exact Example.length_zero ((mul_eq_zero.mp eq).resolve_left he).le

theorem undo {R : Frame} (h : R ∈ frames) (v : V) :
    act (transpose R) (act R v) = v := by
  unfold transpose
  rw [basis_read]
  change ∀ i j, inner3 (R i) (R j) = if i=j then 1 else 0 at h
  simp only [Example.readAxes,Example.expand_right,h]
  norm_num [show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide,
    show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

theorem redo {R : Frame} (h : R ∈ frames) (v : V) :
    act R (act (transpose R) v) = v := by
  apply sub_eq_zero.mp
  apply span h
  intro i
  rw [dot_subR,Example.expand_right]
  unfold transpose
  rw [basis_read]
  change ∀ i j, inner3 (R i) (R j) = if i=j then 1 else 0 at h
  fin_cases i <;> norm_num [Example.readAxes,h,show (0:Axis) ≠ 2 by decide,
    show (1:Axis) ≠ 2 by decide,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,
    show (⟨2,by decide⟩ : Axis) = 2 by rfl]

theorem on_standard (R : Frame) (i : Axis) : act R (standard i)=R i := by
  fin_cases i <;> norm_num [act,standard,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  rfl

theorem transpose_mem {R : Frame} (h : R ∈ frames) : transpose R ∈ frames := by
  intro i j
  rw [← on_standard (transpose R) i,← on_standard (transpose R) j,← isometry h,
    redo h,redo h]
  exact standard_mem i j

theorem force_frame {X : Site → V} {c : ℝ} (p : Pyramid X c)
    {R Q : Frame} (e : ∀ i, act R (X i) = act Q (X i)) : R=Q := by
  have eq (v : V) : act (transpose R) v=act (transpose Q) v := by
    apply p.unique
    intro i
    rw [← transposed,← transposed,e]
  funext i
  apply sub_eq_zero.mp
  apply Example.length_zero
  have he : inner3 (R i) (R i-Q i) = inner3 (Q i) (R i-Q i) := by
    have hd : ∀ v, inner3 (R i) v=inner3 (Q i) v := by
      intro v
      rw [← on_standard R,← on_standard Q,transposed,transposed,eq]
    exact hd _
  rw [sq3,Example.dot_subL,he,sub_self]

end Tammes23.Chamber
