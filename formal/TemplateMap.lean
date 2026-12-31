import TemplateRows

/-! # Lifting the rational frame tests to the real packing

A chart mark denotes a real unit vector. The error bound here is
relative to the integer directions in each template, without reference
to the process which proposed the corners or the coordinate frames.
-/

noncomputable section
namespace Tammes23.Example
open Grid
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def frac3 (p : Z3) (d : ℤ) : V := ((p.1:ℝ)/d,(p.2.1:ℝ)/d,(p.2.2:ℝ)/d)
def liftFrame (f : ChartData) : Frame := fun i => frac3 (column f i) f.scale
def ray (m : Mark) : V := frac3 (chartNum m) (chartDen m)

theorem ray_none : ray none = (0,0,1) := by norm_num [ray,frac3,chartDen,chartNum]

theorem ray_chart (p : Pt) : ray (some p) = stereo (liftPt Mesh.M p) := by
  have h := Mesh.mr_pos
  have he : ((chartDen (some p):ℤ):ℝ) = (Mesh.M:ℝ)^2 * ell (liftPt Mesh.M p) :=
    energy_scale Mesh.m_pos p
  unfold ray frac3
  rw [he]
  have hh := ell_pos (liftPt Mesh.M p)
  simp only [chartNum,stereo,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_sub,Int.cast_add]
  ext <;> dsimp only [liftPt,rad] at hh ⊢ <;> field_simp

theorem den_pos (m : Mark) : 0 < (chartDen m:ℝ) := by
  cases m with
  | none => norm_num [chartDen]
  | some p =>
    change 0 < (energy Mesh.M p:ℝ)
    rw [energy_scale Mesh.m_pos]
    exact mul_pos (pow_pos Mesh.mr_pos _) (ell_pos _)

theorem ratio_dot (p q : Z3) (d : ℤ) :
    inner3 (frac3 p d) (frac3 q d) = (dZ p q:ℝ)/(d:ℝ)^2 := by
  simp only [inner3,frac3,dZ,Int.cast_add,Int.cast_mul,div_eq_mul_inv]
  ring

theorem lift_mem {f : ChartData} (hf : f ∈ targetFrames) : liftFrame f ∈ frames := by
  have ok := all_frames f hf
  have hd : 0 < (f.scale:ℝ) := by exact_mod_cast ok.1
  intro a b
  unfold liftFrame
  rw [ratio_dot,ok.2.2.2.1 a b]
  split_ifs <;> simp [hd.ne']

theorem axis_formula (f : ChartData) (a : Axis) (m : Mark) :
    axis (act (liftFrame f) (ray m)) a =
      (dZ (rowAt f a) (chartNum m):ℝ)/((f.scale:ℝ)*chartDen m) := by
  have c0 : column f 0 = f.cols.1 := rfl
  have c1 : column f 1 = f.cols.2.1 := rfl
  have c2 : column f 2 = f.cols.2.2 := rfl
  simp only [act,liftFrame,c0,c1,c2,ray,frac3,dZ,rowAt,axis,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add,
    Int.cast_add,Int.cast_mul,div_eq_mul_inv,mul_inv_rev]
  split_ifs <;> ring

theorem normalized_error {n m d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (h : |n*10^50-m*d*e| ≤ 6*10^41*d*e) : |10^50*(n/(d*e))-m| ≤ 6*10^41 := by
  rw [show 10^50*(n/(d*e))-m=(n*10^50-m*d*e)/(d*e) by field_simp,
    abs_div,abs_of_pos (mul_pos hd he),div_le_iff₀ (mul_pos hd he)]
  linarith only [h]

theorem map_error {f : ChartData} (hf : f ∈ targetFrames) (i : Site) (a : Axis) :
    |10^50*axis (act (liftFrame f) (ray (labelAt f i))) a -
      (centerI (i,a):ℝ)| ≤ 6*10^41 := by
  have ok := all_frames f hf
  rw [axis_formula]
  apply normalized_error (by exact_mod_cast ok.1) (den_pos _)
  exact_mod_cast ok.2.2.2.2 i a

theorem coordinate_error {f : ChartData} (hf : f ∈ targetFrames) {x : Site → V}
    (box : ∀ j, |diff (flat x) j| ≤ 10^15) (i : Site) (a : Axis) :
    (axis (x i) a-axis (act (liftFrame f) (ray (labelAt f i))) a)^2 ≤ (7/10^9)^2 := by
  have h := box (i,a)
  have k := map_error hf i a
  simp only [abs_le,diff,flat] at h k
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; constructor <;>
    linarith only [h,k]) 2

theorem map_chord {f : ChartData} (hf : f ∈ targetFrames) {x : Site → V}
    (box : ∀ j, |diff (flat x) j| ≤ 10^15) (i : Site) :
    chord (x i) (act (liftFrame f) (ray (labelAt f i))) ≤ 3*(7/10^9)^2 := by
  have hh (u v : V) : chord u v =
      (axis u 0-axis v 0)^2+(axis u 1-axis v 1)^2+(axis u 2-axis v 2)^2 := rfl
  rw [hh]
  linarith only [coordinate_error hf box i 0,coordinate_error hf box i 1,
    coordinate_error hf box i 2]

end Tammes23.Example
