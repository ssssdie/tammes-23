import Hinge

/-! # Rotate a block; restore the two missing joints

The two moving hinge positions are the only exceptional sites. Every
other contact is internal to either the moving block or its complement.
This gives the desired vertex of degree at least three.
-/

noncomputable section
namespace Tammes23.Example
open Set Filter
open scoped Topology
set_option maxHeartbeats 1800000

def inside (v : ℕ → Label) (j : ℕ) := v '' Ico 2 j

def flex (v : ℕ → Label) (j : ℕ) (w : Packing) (u : V) (p q : ℝ → V) (t : ℝ) (i : Label) :=
  if i=v 1 then p t else if i=v j then q t else rotateSome (inside v j) u w t i

structure Block (v : ℕ → Label) (j : ℕ) : Prop where
  lo : 3 ≤ j
  hi : j ≤ 9
  uniq : UniqueTo v 10

variable {v : ℕ → Label} {j : ℕ} {w : Packing} {u : V} {p q : ℝ → V}

theorem Block.neq (b : Block v j) {a c : ℕ} (ha : a ≤ 10) (hc : c ≤ 10)
    (h : a ≠ c) : v a ≠ v c := fun e => h (b.uniq _ ha _ hc e)

theorem Block.fixed (b : Block v j) (w : Packing) (u : V) (p q : ℝ → V) (t : ℝ)
    (k : ℕ) (hk : k=0 ∨ k=j+1) : flex v j w u p q t (v k) = w (v k) := by
  classical
  have lo := b.lo
  have hi := b.hi
  have nk : v k ∉ inside v j := by
    rintro ⟨i,⟨il,ih⟩,e⟩
    exact (b.neq (by omega) (by omega) (by omega)) e
  have n1 : v k ≠ v 1 := b.neq (by omega) (by omega) (by omega)
  have nj : v k ≠ v j := b.neq (by omega) (by omega) (by omega)
  simp only [flex,n1,nj,rotateSome,nk,if_false]

theorem Block.moving (b : Block v j) (w : Packing) (u : V) (p q : ℝ → V) (t : ℝ)
    {k : ℕ} (hk : 2 ≤ k) (hl : k < j) :
    flex v j w u p q t (v k) = spin u t (w (v k)) := by
  classical
  have hi := b.hi
  have nk : v k ∈ inside v j := ⟨k,⟨hk,hl⟩,rfl⟩
  have n1 : v k ≠ v 1 := b.neq (by omega) (by omega) (by omega)
  have nj : v k ≠ v j := b.neq (by omega) (by omega) (by omega)
  simp only [flex,n1,nj,rotateSome,nk,if_false,if_true]

theorem Block.last (b : Block v j) (w : Packing) (u : V) (p q : ℝ → V) (t : ℝ) :
    flex v j w u p q t (v j) = q t := by
  have lo := b.lo
  have hi := b.hi
  have n1 : v j ≠ v 1 := b.neq (by omega) (by omega) (by omega)
  simp [flex,n1]

theorem flex_zero (v : ℕ → Label) (j : ℕ) (w : Packing) (u : V)
    (hp : p 0=w (v 1)) (hq : q 0=w (v j)) : flex v j w u p q 0=w := by
  funext i
  unfold flex
  rw [some_zero,hp,hq]
  split_ifs <;> simp_all

theorem flex_regular (v : ℕ → Label) (j : ℕ) (w : Packing) (u : V)
    (hp : Regular p) (hq : Regular q) : Regular (flex v j w u p q) := by
  filter_upwards [hp,hq,some_cont (inside v j) u w] with t a b c
  apply continuousAt_pi.mpr
  intro i
  unfold flex
  by_cases h1 : i=v 1
  · simpa only [h1,if_true] using a
  by_cases hj : i=v j
  · simpa only [if_neg h1,if_pos hj] using b
  simp only [if_neg h1,if_neg hj]
  exact (continuousAt_pi.mp c) i

theorem flex_units (v : ℕ → Label) (j : ℕ) {w : Packing} (hw : spherical w) (u : V)
    {t : ℝ} (hp : sq3 (p t)=1) (hq : sq3 (q t)=1) :
    spherical (flex v j w u p q t) := by
  intro i
  unfold flex
  split_ifs
  · exact hp
  · exact hq
  · exact some_unit _ _ hw _ i

variable {G : Network} {S : Set Packing}

theorem block_closed (l : Level G S) (thin : Thin G) (st : Steps G v)
    {a c : Label} (ha : a ∈ inside v j) (h1 : c ≠ v 1) (hj : c ≠ v j) (he : G a c) :
    c ∈ inside v j := by
  obtain ⟨k,⟨lo,hi⟩,rfl⟩ := ha
  rcases st.neighbors l thin (by omega) he with h|h
  · have ne : k-1 ≠ 1 := fun e => h1 (e ▸ h)
    exact ⟨k-1,⟨by omega,by omega⟩,h.symm⟩
  · have ne : k+1 ≠ j := fun e => hj (e ▸ h)
    exact ⟨k+1,⟨by omega,by omega⟩,h.symm⟩

theorem flex_edges (l : Level G S) (thin : Thin G) (st : Steps G v) (b : Block v j)
    (hw : w ∈ S) (u : V) (p q : ℝ → V) (t : ℝ)
    (h1 : inner3 (w (v 0)) (p t) = cap) (h2 : inner3 (p t) (spin u t (w (v 2))) = cap)
    (h3 : inner3 (spin u t (w (v (j-1)))) (q t) = cap)
    (h4 : inner3 (q t) (w (v (j+1))) = cap) : locked G (flex v j w u p q t) := by
  classical
  let f := flex v j w u p q t
  have lo := b.lo
  have first (a : Label) (ha : G (v 1) a) : inner3 (f (v 1)) (f a) = cap := by
    have e1 : f (v 1) = p t := by simp [f,flex]
    rw [e1]
    rcases st.neighbors l thin (by decide) ha with h|h
    · rw [h,swap_pair]
      change inner3 (flex v j w u p q t (v 0)) _ = _
      rw [b.fixed _ _ _ _ _ _ (Or.inl rfl)]
      exact h1
    · rw [h]
      change inner3 _ (flex v j w u p q t (v 2)) = _
      rw [b.moving _ _ _ _ _ le_rfl (by omega)]
      exact h2
  have last (a : Label) (ha : G (v j) a) : inner3 (f (v j)) (f a) = cap := by
    unfold f
    rw [b.last]
    rcases st.neighbors l thin (by omega) ha with h|h
    · rw [h,swap_pair,b.moving _ _ _ _ _ (by omega) (by omega)]
      exact h3
    · rw [h,b.fixed _ _ _ _ _ _ (Or.inr rfl)]
      exact h4
  intro a c he
  change inner3 (f a) (f c) = cap
  by_cases a1 : a=v 1
  · subst a; exact first c he
  by_cases aj : a=v j
  · subst a; exact last c he
  by_cases c1 : c=v 1
  · subst c; rw [swap_pair]; exact first a (l.symm he)
  by_cases cj : c=v j
  · subst c; rw [swap_pair]; exact last a (l.symm he)
  have iff : a ∈ inside v j ↔ c ∈ inside v j :=
    ⟨fun h => block_closed l thin st h c1 cj he,fun h => block_closed l thin st h a1 aj (l.symm he)⟩
  have old := (l.exact_edges w hw _ _).mp he
  simp only [f,flex,if_neg a1,if_neg aj,if_neg c1,if_neg cj,rotateSome,iff]
  split
  · rw [spin_dot]; exact old
  · exact old

theorem Level.fork (l : Level G S) : Fork G := by
  by_contra no
  have thin := thin_of_no_fork no
  obtain ⟨v,w,j,st,hw,lo,hi,first,last,high⟩ := l.two_bends thin
  have b : Block v j := ⟨lo,hi,st.unique l thin _ (by decide)⟩
  have hu := (l.good hw).1
  obtain ⟨u,gain⟩ := rotate_closer (hu _) (hu _) first.2
  have us (i : ℕ) (t : ℝ) : sq3 (spin u t (w (v i))) = 1 := by
    unfold sq3; rw [spin_dot];exact hu _
  obtain ⟨p,p0,pc,ph⟩ := hinge_path (x:=fun _ => w (v 0)) (y:=w (v 1))
    continuous_const (spin_cont u (w (v 2))) (fun _ => hu _) (hu _) (us 2)
    (st.contact l hw 0) (by rw [spin_zero];exact st.contact l hw 1)
    (by rw [spin_zero];exact first)
  obtain ⟨q,q0,qc,qh⟩ := hinge_path (z:=fun _ => w (v (j+1))) (y:=w (v j))
    (spin_cont u (w (v (j-1)))) continuous_const (us _) (hu _) (fun _ => hu _)
    (by rw [spin_zero];simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using st.contact l hw (j-1))
    (st.contact l hw j) (by rw [spin_zero];exact last)
  apply no_gain l hw high (flex v j w u p q) (flex_zero _ _ _ _ p0 q0) (flex_regular _ _ _ _ pc qc)
  · filter_upwards [ph,qh] with t hp hq
    exact ⟨flex_units _ _ hu _ hp.1 hq.1,flex_edges l thin st b hw u p q t
      hp.2.1 hp.2.2 hq.2.1 hq.2.2⟩
  · filter_upwards [gain] with t ht
    rw [b.fixed _ _ _ _ _ _ (Or.inl rfl),b.moving _ _ _ _ _ le_rfl (by omega)]
    exact ht

end Tammes23.Example
