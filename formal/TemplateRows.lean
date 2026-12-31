import TemplateData

/-! # Kernel verification of every orthogonal matrix and target

Each integer inequality compares the image of an exact rational
direction with the centre of the certified affine box. No floating-
point comparison or original unrounded corner is used.
-/

namespace Tammes23.Example
open Grid
set_option maxRecDepth 32000
set_option maxHeartbeats 150000000

def dZ (x y : Z3) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def column (f : ChartData) (k : Axis) := axis f.cols k
def labelAt (f : ChartData) (i : Site) := f.targets.getD i.val none

def chartNum : Mark → Z3
  | none => (0,0,1)
  | some p => (2*Mesh.M*p.1,2*Mesh.M*p.2,p.1^2+p.2^2-Mesh.M^2)

def chartDen : Mark → ℤ
  | none => 1
  | some p => Mesh.M^2+p.1^2+p.2^2

def rowAt (f : ChartData) (a : Axis) : Z3 :=
  (axis f.cols.1 a,axis f.cols.2.1 a,axis f.cols.2.2 a)

abbrev CoeffOK (f : ChartData) (i : Site) (a : Axis) :=
  |dZ (rowAt f a) (chartNum (labelAt f i))*10^50 -
    centerI (i,a)*f.scale*chartDen (labelAt f i)| ≤ 6*10^41*f.scale*chartDen (labelAt f i)

abbrev FrameOK (f : ChartData) :=
  0 < f.scale ∧ labelAt f f.north = none ∧ f.targets.length = 22 ∧
  (∀ a b : Axis, dZ (column f a) (column f b) = if a=b then f.scale^2 else 0) ∧
  ∀ i a, CoeffOK f i a

theorem template_count : targetFrames.length = 92 := by decide +kernel

theorem all_frames : ∀ f ∈ targetFrames, FrameOK f := by decide +kernel

end Tammes23.Example
