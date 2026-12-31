import CapCut
import Repair

/-! # A second cut for the enlarged chamber

This rational direction is near the normalized outer vertex. Testing
the same adjacency data with one different bounding halfspace
confines the whole relaxed chamber to a small spherical cap.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Site)
set_option maxHeartbeats 2300000
set_option maxRecDepth 34000

def safePoint : V := (-50890362062500000/103288531099266449,
   32609961187500000/103288531099266449,-83757281099266449/103288531099266449)
def safeBox : Cube := (⟨-49270099517236160315295335850075277224154062635159,1⟩,
  ⟨31571715504560597468696947427435727319413325505322,1⟩,
  ⟨-81090591770320267287485030391617234757333103502461,1⟩)

def levelWide : ℝ := 722848/10^6
def safePlane : ℝ := 1 - 1/32000000
def wideB : Band := ⟨722848*10^44,0⟩
def planeB : Band := ⟨99999996875*10^39,0⟩
def marginB : Band := ⟨198*10^43,0⟩

theorem safe_unit : sq3 safePoint=1 := by norm_num [sq3,inner3,safePoint]
theorem safe_enclosed : Enclosed safeBox safePoint := by
  norm_num [Enclosed,safeBox,safePoint,Sat,den,abs_le]

def caps (X : Site → V) : RealRows :=
  ⟨fun i => if h : i.val<22 then X ⟨i.val,h⟩ else safePoint,
   fun i => if i.val<22 then levelWide else safePlane⟩
def capBoxes : IntRows :=
  ⟨fun i => if h : i.val<22 then base ⟨i.val,h⟩ else safeBox,
   fun i => if i.val<22 then wideB else planeB⟩

theorem caps_fit {X : Site → V} (h : Located X) :
    Encloses capBoxes (caps X) := by
  intro i
  unfold capBoxes caps
  dsimp
  split_ifs
  · exact ⟨located_sites h _,by norm_num [Sat,wideB,levelWide,den]⟩
  · exact ⟨safe_enclosed,by norm_num [Sat,planeB,safePlane,den]⟩

set_option maxHeartbeats 180000000 in
theorem caps_checked : (∀ i, Checked capBoxes i) ∧
    ∀ i, hi (dp (base i) safeBox) < lo (threshold-marginB) := by decide +kernel

theorem safe_slack {X : Site → V} {c : ℝ} (h : Located X) (hc : Sat threshold c) (i : Site) :
    inner3 (X i) safePoint ≤ c-198/10^7 :=
  (((located_sites h i).dot safe_enclosed).lt
    (hc.sub (show Sat marginB (198/10^7) by norm_num [Sat,marginB,den])) (caps_checked.2 i)).le

theorem safe_cap {X : Site → V} (h : Located X) {y : V} (hy : y ∈ chamber X levelWide) :
    chord y safePoint ≤ (1/4000)^2 := by
  by_contra! gt
  apply dual_cover (cut_cover (caps_fit h) caps_checked.1) hy.1
  intro i
  simp only [caps]
  split_ifs
  · exact hy.2 _
  rw [Example.swap_pair,unit_dot hy.1 safe_unit,safePlane]
  linarith

end Tammes23.Chamber
