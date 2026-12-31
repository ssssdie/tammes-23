import DualProof

/-! # Minimizing over the full orthogonal group

An orthogonal frame consists of its three columns. The minimum below
is attained, and is continuous even if the closest frame is nonunique.
-/

noncomputable section
open Finset
namespace Tammes23.Example
set_option maxHeartbeats 1700000

abbrev Frame := Axis → V
def frames : Set Frame := {R | ∀ i j, inner3 (R i) (R j) = if i=j then 1 else 0}

def standard (i : Axis) : V :=
  if i=0 then (1,0,0) else if i=1 then (0,1,0) else (0,0,1)

def act (R : Frame) (x : V) : V := x.1 • R 0 + x.2.1 • R 1 + x.2.2 • R 2
def orient (R : Frame) (y : Site → V) (i : Site) := act R (y i)

theorem standard_mem : standard ∈ frames := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [inner3,standard]

theorem act_standard (x : V) : act standard x = x := by
  simp [act,standard,Prod.smul_mk,Prod.mk_add_mk]

theorem expand_left (x y : V) (R : Frame) :
    inner3 (act R x) y =
    x.1*inner3 (R 0) y + x.2.1*inner3 (R 1) y + x.2.2*inner3 (R 2) y := by
  simp only [inner3,act,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem expand_right (x y : V) (R : Frame) :
    inner3 x (act R y) =
    y.1*inner3 x (R 0) + y.2.1*inner3 x (R 1) + y.2.2*inner3 x (R 2) := by
  rw [swap_pair,expand_left,swap_pair (R 0),swap_pair (R 1),swap_pair (R 2)]

theorem isometry {R : Frame} (hR : R ∈ frames) (x y : V) :
    inner3 (act R x) (act R y) = inner3 x y := by
  change ∀ i j, inner3 (R i) (R j) = if i=j then 1 else 0 at hR
  rw [expand_left]
  simp only [expand_right,hR]
  norm_num [inner3, show (0:Axis) ≠ 2 by decide, show (1:Axis) ≠ 2 by decide,
    show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]

theorem action_unit {R : Frame} {y : Site → V} (hR : R ∈ frames) (hu : UnitTuple y) :
    UnitTuple (orient R y) := by
  intro i
  unfold sq3 orient
  rw [isometry hR]
  exact hu i

theorem action_below {R : Frame} {y : Site → V} {m : ℝ} (hR : R ∈ frames) (hy : Below y m) :
    Below (orient R y) m := by
  intro i j hij
  unfold orient
  rw [isometry hR]
  exact hy i j hij

theorem dot_cont {α : Type} [TopologicalSpace α] {f g : α → V}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => inner3 (f x) (g x) := by
  exact ((hf.fst.mul hg.fst).add (hf.snd.fst.mul hg.snd.fst)).add (hf.snd.snd.mul hg.snd.snd)

theorem act_cont {α : Type} [TopologicalSpace α] {f : α → Frame} {g : α → V}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => act (f x) (g x) := by
  exact ((hg.fst.smul ((continuous_apply 0).comp hf)).add
    (hg.snd.fst.smul ((continuous_apply 1).comp hf))).add
    (hg.snd.snd.smul ((continuous_apply 2).comp hf))

theorem frames_compact : IsCompact frames := by
  have closed : IsClosed frames := by
    have he : frames = ⋂ i : Axis, ⋂ j : Axis,
        {R : Frame | inner3 (R i) (R j) = if i=j then 1 else 0} := by
      ext R; simp only [frames,Set.mem_iInter,Set.mem_setOf_eq]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (dot_cont (continuous_apply i) (continuous_apply j)) continuous_const
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a:=fun _ : Axis => ((-1,-1,-1):V)) (b:=fun _ => ((1,1,1):V))) closed
  intro R h
  have hunit (i : Axis) : inner3 (R i) (R i) = 1 := by simpa using h i i
  have bounds (i : Axis) :
      |(R i).1| ≤ 1 ∧ |(R i).2.1| ≤ 1 ∧ |(R i).2.2| ≤ 1 := by
    have hi := hunit i
    unfold inner3 at hi
    simp only [← sq_le_one_iff_abs_le_one]
    constructor
    · nlinarith [sq_nonneg (R i).2.1,sq_nonneg (R i).2.2]
    constructor
    · nlinarith [sq_nonneg (R i).1,sq_nonneg (R i).2.2]
    · nlinarith [sq_nonneg (R i).1,sq_nonneg (R i).2.1]
  constructor <;> intro i <;> obtain ⟨s,t,u⟩ := bounds i <;>
    rw [abs_le] at s t u
  · exact ⟨s.1,t.1,u.1⟩
  · exact ⟨s.2,t.2,u.2⟩

def cost (x y : Site → V) (R : Frame) := Radius x (orient R y)
def orbitDist (x y : Site → V) := sInf (cost x y '' frames)

theorem cost_cont {α : Type} [TopologicalSpace α] {f : α → Frame} {g : α → Site → V}
    (x : Site → V) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => cost x (g a) (f a) := by
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum
  intro i _
  have h := act_cont hf ((continuous_apply i).comp hg)
  exact (((continuous_const.sub h.fst).pow 2).add
    ((continuous_const.sub h.snd.fst).pow 2)).add ((continuous_const.sub h.snd.snd).pow 2)

theorem dist_cont (x : Site → V) : Continuous (orbitDist x) :=
  frames_compact.continuous_sInf (f:=cost x) (cost_cont x continuous_snd continuous_fst)

theorem attained (x y : Site → V) :
    ∃ R ∈ frames, orbitDist x y = cost x y R ∧ ∀ Q ∈ frames, cost x y R ≤ cost x y Q :=
  frames_compact.exists_sInf_image_eq_and_le ⟨standard,standard_mem⟩
    (f:=cost x y) (cost_cont x continuous_id continuous_const).continuousOn

theorem dist_nonneg (x y : Site → V) : 0 ≤ orbitDist x y := by
  obtain ⟨R,_,h,_⟩ := attained x y
  rw [h]; exact Real.sqrt_nonneg _

theorem dist_le (x y : Site → V) : orbitDist x y ≤ Radius x y := by
  obtain ⟨R,_,h,le⟩ := attained x y
  rw [h]
  have hs : orient standard y = y := funext fun i => act_standard (y i)
  simpa only [cost,hs] using le standard standard_mem

theorem dist_zero {x y : Site → V} (h : orbitDist x y = 0) :
    ∃ R ∈ frames, x = orient R y := by
  obtain ⟨R,hR,eq,_⟩ := attained x y
  exact ⟨R,hR,radius_zero (eq.symm.trans h)⟩

end Tammes23.Example
