import PlaneTurn

/-! # The two components of the orthogonal group

Volume separates the components. After the first two columns have
been aligned by continuous rotations, volume fixes the third.
-/

noncomputable section
namespace Tammes23.Chamber
open Example (Frame Axis frames dot_subL dot_subR swap_pair turn)
set_option maxHeartbeats 2300000

def orientation (R : OGroup) := vol (R.val 0) (R.val 1) (R.val 2)

theorem two_signs (R : OGroup) : orientation R=1 ∨ orientation R= -1 := by
  have e : (orientation R-1)*(orientation R+1)=0 := by
    unfold orientation
    linarith only [frame_det R.property]
  rcases mul_eq_zero.mp e with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem orientation_cont : Continuous orientation := by
  have col (i : Axis) : Continuous (fun R : OGroup => R.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact Example.dot_cont (col 0) (Example.turn_cont (col 1) (col 2))

theorem fixed_orientation {R Q : OGroup} (h : Q ∈ connectedComponent R) :
    orientation R = orientation Q := by
  have impossible (U W : OGroup) (hu : U ∈ connectedComponent R) (hw : W ∈ connectedComponent R)
      (a : orientation U= -1) (b : orientation W=1) : False := by
    obtain ⟨T,_,he⟩ := isPreconnected_connectedComponent.intermediate_value₂ hu hw
      orientation_cont.continuousOn (continuousOn_const (c:=(0:ℝ))) (by linarith) (by linarith)
    rcases two_signs T with s|s <;> linarith
  rcases two_signs R with hr|hr <;> rcases two_signs Q with hq|hq
  · exact hr.trans hq.symm
  · exact (impossible _ _ h mem_connectedComponent hq hr).elim
  · exact (impossible _ _ mem_connectedComponent h hr hq).elim
  · exact hr.trans hq.symm

theorem third_forced {R Q : OGroup} (a : R.val 0=Q.val 0) (b : R.val 1=Q.val 1)
    (e : orientation R=orientation Q) : R=Q := by
  have z (i : Axis) (ne : i ≠ 2) (h : R.val i=Q.val i) :
      inner3 (Q.val i) (R.val 2-Q.val 2)=0 := by
    rw [dot_subR,← h,R.property,if_neg ne,h,Q.property,if_neg ne,sub_zero]
  have left := z 0 (by decide) a
  have right := z 1 (by decide) b
  have last : inner3 (R.val 2-Q.val 2) (turn (Q.val 0) (Q.val 1))=0 := by
    unfold orientation at e
    rw [a,b] at e
    rw [dot_subL,sub_eq_zero]
    exact (cycle _ _ _).trans (e.trans (cycle _ _ _).symm)
  have eq := frame_identity (Q.val 0) (Q.val 1) (Q.val 2) (R.val 2-Q.val 2) (R.val 2-Q.val 2)
  rw [left,right,last,zero_mul,zero_mul,mul_zero,zero_add,zero_add] at eq
  have ne : vol (Q.val 0) (Q.val 1) (Q.val 2) ≠ 0 := by
    intro hz
    have hh := frame_det Q.property
    rw [hz] at hh
    norm_num at hh
  have d : R.val 2=Q.val 2 := sub_eq_zero.mp (Example.length_zero
    ((mul_eq_zero.mp eq).resolve_left ne).le)
  apply Subtype.ext
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact d

theorem same_orientation {R Q : OGroup} (e : orientation R=orientation Q) :
    Q ∈ connectedComponent R := by
  have unit (i : Axis) : sq3 (Q.val i)=1 := by simpa [sq3] using Q.property i i
  obtain ⟨U,hu,h0,_⟩ := aligned_turn R 0 1 (by decide) (unit 0)
  obtain ⟨W,hw,h1,fix⟩ := aligned_turn U 1 2 (by decide) (unit 1)
  have perp : inner3 (Q.val 1) (U.val 0)=0 := by rw [h0,Q.property,if_neg (by decide)]
  have he := third_forced ((fix 0 (by decide) (by decide) perp).trans h0) h1
    (((fixed_orientation hw).symm.trans (fixed_orientation hu).symm).trans e)
  rw [connectedComponent_eq hu,← he]
  exact hw

theorem frame_components (R Q : OGroup) :
    Q ∈ connectedComponent R ↔ orientation R=orientation Q :=
  ⟨fixed_orientation,same_orientation⟩

def sampleFrame (r : Bool) : OGroup := ⟨Tree.mirror r,Tree.mirror_mem r⟩

theorem sample_sign (r : Bool) : orientation (sampleFrame r) = if r then -1 else 1 := by
  cases r <;> norm_num [sampleFrame,orientation,vol,Tree.mirror,Example.standard,
    turn,inner3,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

end Tammes23.Chamber
