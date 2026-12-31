import Collar

/-! # Recovering labels and handedness in the isolation collar -/

noncomputable section
namespace Tammes23.Chamber
open Example (Site Label Packing first22 chosen error configs act frames Frame isometry Order23)
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000

def order (a : Indexing) : Order23 := numbered.symm.trans a.perm

variable {X : Site → V} {y : Packing} {c : ℝ} {a : Indexing}

theorem order_some (a : Indexing) (i : Site) :
    order a (Tree.embed i) = a.perm (some i) := by
  change a.perm (numbered.symm (numbered (some i))) = _
  rw [Equiv.symm_apply_apply]

theorem chosen_at (a : Indexing) (y : Packing) (i : Site) :
    chosen (order a) y i = y (a.perm (some i)) :=
  congrArg y (order_some a i)

theorem assembled_core (p : Pyramid X c) (s : Parameters) :
    chosen (order s.1) (assemble p s) = Example.orient s.2.1.val X := by
  funext i
  rw [chosen_at,assemble_at]
  rfl

theorem assembled_aligned (p : Pyramid X c) (s : Parameters) :
    Aligns X (moving p s.2.2) (assemble p s) s.1.perm := by
  refine ⟨_,transpose_mem s.2.1.property,?_⟩
  intro i
  rw [assemble_at,undo s.2.1.property]

theorem aligned_zero {v : V} (h : Aligns X v y a.perm) : error X (order a) y=0 := by
  obtain ⟨Q,hq,eq⟩ := h
  obtain ⟨R,_,he,least⟩ := Example.attained X (chosen (order a) y)
  have hx : Example.orient Q (chosen (order a) y)=X := by
    funext i
    rw [Example.orient,chosen_at,eq];rfl
  have hz : Example.cost X (chosen (order a) y) Q=0 := by
    rw [Example.cost,hx]
    norm_num [Example.Radius,chord]
  exact le_antisymm (he.trans_le ((least Q hq).trans_eq hz)) (Example.dist_nonneg _ _)

theorem aligned_of_core (hy : y ∈ configs c)
    (h : ∃ R ∈ frames, X = Example.orient R (chosen (order a) y)) :
    ∃ v : chamber X c, Aligns X v.val y a.perm := by
  obtain ⟨R,hR,e⟩ := h
  have eq (i : Site) : X i=act R (y (a.perm (some i))) := by
    rw [e,Example.orient,chosen_at]
  let v := act R (y (a.perm none))
  have hv : v ∈ chamber X c := by
    constructor
    · rw [sq3,show v=act R _ by rfl,isometry hR]
      exact hy.1 _
    intro i
    rw [eq,show v=act R _ by rfl,isometry hR]
    exact hy.2 _ _ (a.perm.injective.ne (Option.some_ne_none _))
  refine ⟨⟨_,hv⟩,R,hR,?_⟩
  intro i
  cases i with
  | none => rfl
  | some i => exact (eq i).symm

theorem labels_agree (h : Core X c) (p : Pyramid X c)
    {u v : chamber X c} {b : Indexing} (ha : Aligns X u.val y a.perm)
    (hb : Aligns X v.val y b.perm) : a=b := by
  obtain ⟨R,hr,er⟩ := ha
  obtain ⟨Q,hq,eq⟩ := hb
  let e := a.perm.trans b.perm.symm
  have rel (i : Slot) : b.perm (e i) = a.perm i := b.perm.apply_symm_apply _
  have hh : SameGram X u.val v.val e := by
    intro i j
    rw [← er,← er,← eq,← eq,rel,rel,isometry hr,isometry hq]
  have fix := (unique_parameter h p u v e hh).2
  have ab : a.perm=b.perm := by
    apply Equiv.ext
    intro i
    have he := rel i
    rw [fix] at he
    exact he.symm
  cases a;cases b;exact congrArg Indexing.mk ab

theorem vol_action (R : Frame) (x y z : V) :
    vol (act R x) (act R y) (act R z) = vol (R 0) (R 1) (R 2) * vol x y z := by
  simp only [act,vol,Example.turn,inner3,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem assembled_sign (p : Pyramid X c) (s : Parameters) :
    detX (chosen (order s.1) (assemble p s)) = orientation s.2.1 * detX X := by
  rw [assembled_core]
  exact vol_action _ _ _ _

theorem located_positive (hx : Located X) : 0 < detX X :=
  ((located_sites hx 5).dot ((located_sites hx 16).cross (located_sites hx 9))).pos
    checked_tip.1

end Tammes23.Chamber
