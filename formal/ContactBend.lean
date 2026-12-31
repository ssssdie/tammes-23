import ContactWalk

/-! # Two available bends in a contact chain

Eight successive straight steps at the prescribed separation would
bring the last vertex too close to the first. This calculation uses the
rational threshold directly, not a numerical inverse cosine.
-/

noncomputable section
namespace Tammes23.Example
set_option maxHeartbeats 2400000

def Bends (x z : V) := 2*cap^2-1 < inner3 x z ∧ inner3 x z < 1

theorem nz_length (x : V) : 0 ≤ sq3 x := by
  unfold sq3 inner3
  nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]

theorem length_zero {x : V} (h : sq3 x ≤ 0) : x = 0 := by
  have he : x.1^2+x.2.1^2+x.2.2^2 ≤ 0 := by unfold sq3 inner3 at h;nlinarith
  have a := sq_nonneg x.1
  have b := sq_nonneg x.2.1
  have c := sq_nonneg x.2.2
  have z (r : ℝ) (hr : r^2 ≤ 0) : r = 0 := sq_eq_zero_iff.mp (le_antisymm hr (sq_nonneg _))
  exact Prod.ext (z _ (by linarith)) (Prod.ext (z _ (by linarith)) (z _ (by linarith)))

theorem same_unit {x y : V} (hx : sq3 x = 1) (hy : sq3 y = 1)
    (hd : inner3 x y = 1) : x=y := by
  apply sub_eq_zero.mp
  apply length_zero
  unfold sq3 at hx hy ⊢
  rw [dot_subL,dot_subR,dot_subR,swap_pair y x,hx,hy,hd]
  norm_num

theorem straight {x y z : V} (hx : sq3 x = 1) (hy : sq3 y = 1) (hz : sq3 z = 1)
    (hxy : inner3 x y = cap) (hyz : inner3 y z = cap)
    (h : inner3 x z ≤ 2*cap^2-1) :
    x+z = (2*cap) • y := by
  apply sub_eq_zero.mp
  apply length_zero
  unfold sq3 at hx hy hz ⊢
  simp only [dot_addL,dot_addR,dot_subL,dot_subR,dot_mulL,dot_mulR]
  rw [swap_pair z x,swap_pair y x,swap_pair z y,hx,hy,hz,hxy,hyz]
  linarith

theorem eight_steps (r : ℕ → ℝ) (a : r 0 = 1) (b : r 1 = cap)
    (c : ∀ i < 7, r i + r (i+2) = 2*cap*r (i+1)) : cap < r 8 := by
  have h0 := c 0 (by decide)
  have h1 := c 1 (by decide)
  have h2 := c 2 (by decide)
  have h3 := c 3 (by decide)
  have h4 := c 4 (by decide)
  have h5 := c 5 (by decide)
  have h6 := c 6 (by decide)
  norm_num [cap] at b h0 h1 h2 h3 h4 h5 h6 ⊢
  linarith only [a,b,h0,h1,h2,h3,h4,h5,h6]

variable {G : Network} {S : Set Packing} {v : ℕ → Label}

theorem Steps.shift (st : Steps G v) (k : ℕ) : Steps G (fun i => v (k+i)) :=
  ⟨fun i => st.adj (k+i),fun i => st.skip (k+i)⟩

theorem Steps.contact (st : Steps G v) (l : Level G S) {w : Packing} (hw : w ∈ S) (i : ℕ) :
    inner3 (w (v i)) (w (v (i+1))) = cap :=
  (l.exact_edges w hw _ _).mp (st.adj i)

theorem Steps.turning (st : Steps G v) (l : Level G S) (thin : Thin G)
    {w : Packing} (hw : w ∈ S) : ∃ i < 7, Bends (w (v i)) (w (v (i+2))) := by
  by_contra! no
  have hu := (l.good hw).1
  have r (i : ℕ) (hi : i < 7) :
      inner3 (w (v 0)) (w (v i)) + inner3 (w (v 0)) (w (v (i+2))) =
        2*cap*inner3 (w (v 0)) (w (v (i+1))) := by
    have top := ((l.good hw).2 _ _ (st.skip i)).trans_lt cap_lt
    have hle : inner3 (w (v i)) (w (v (i+2))) ≤ 2*cap^2-1 :=
      le_of_not_gt (fun h => no i hi ⟨h,top⟩)
    have eq := straight (hu _) (hu _) (hu _) (st.contact l hw i) (st.contact l hw (i+1)) hle
    rw [← dot_addR,eq,dot_mulR]
  have hi := eight_steps (fun i => inner3 (w (v 0)) (w (v i))) (hu _) (st.contact l hw 0) r
  have ne : v 0 ≠ v 8 := fun h => by
    have := st.unique l thin 8 (by decide) 0 (by decide) 8 le_rfl h
    contradiction
  exact (not_lt.mpr ((l.good hw).2 _ _ ne)) hi

theorem Level.two_bends (l : Level G S) (thin : Thin G) :
    ∃ (v : ℕ → Label) (w : Packing) (j : ℕ), Steps G v ∧ w ∈ S ∧ 3 ≤ j ∧ j ≤ 9 ∧
      Bends (w (v 0)) (w (v 2)) ∧ Bends (w (v (j-1))) (w (v (j+1))) ∧
      ∀ z ∈ S, inner3 (z (v 0)) (z (v 2)) ≤ inner3 (w (v 0)) (w (v 2)) := by
  obtain ⟨p,_,hp,_,_⟩ := l.two 0
  obtain ⟨u,st,_,_⟩ := l.walk_from hp
  obtain ⟨y,hy⟩ := l.inhabited
  obtain ⟨i,_,hi⟩ := st.turning l thin hy
  let v (k : ℕ) := u (i+k)
  have sv : Steps G v := st.shift i
  obtain ⟨w,hw,hmax⟩ := l.farthest_dot (v 0) (v 2)
  have first : Bends (w (v 0)) (w (v 2)) :=
    ⟨hi.1.trans_le (hmax y hy),((l.good hw).2 _ _ (sv.skip 0)).trans_lt cap_lt⟩
  obtain ⟨k,hk,hb⟩ := (sv.shift 2).turning l thin hw
  refine ⟨v,w,k+3,sv,hw,by omega,by omega,first,?_,hmax⟩
  change Bends (w (v (2+k))) (w (v (2+(k+2)))) at hb
  rwa [show k+3-1 = 2+k by omega,show k+3+1 = 2+(k+2) by omega]

end Tammes23.Example
