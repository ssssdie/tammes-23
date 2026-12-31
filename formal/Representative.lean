import MarkedFrame

/-! # Reduction to the subdivision alone

The normalized representative is proved to exist in the same connected
component, before making any assumption on the network of an optimum.
-/

noncomputable section
namespace Tammes23.Example
set_option maxHeartbeats 2200000

theorem anchor_order {a b : Label} (h : a ≠ b) : ∃ ρ : Order23, ρ 0=a ∧ ρ 1=b := by
  let u := Equiv.swap 0 a
  have ha : u 0 = a := Equiv.swap_apply_left _ _
  have h1 : u 1 ≠ a := by rw [← ha]; exact u.injective.ne (by decide)
  refine ⟨u.trans (Equiv.swap (u 1) b),?_,?_⟩
  · rw [Equiv.trans_apply,ha,Equiv.swap_apply_of_ne_of_ne h1.symm h]
  · exact Equiv.swap_apply_left _ _

theorem in_free {ρ : Order23} {i : Label} (h0 : i ≠ ρ 0) (h1 : i ≠ ρ 1) :
    ∃ k : Free, ρ (freeIndex k) = i := by
  obtain ⟨z,rfl⟩ := ρ.surjective i
  have n0 : z ≠ 0 := fun e => h0 (congrArg ρ e)
  have n1 : z ≠ 1 := fun e => h1 (congrArg ρ e)
  have hn : 2 ≤ z.val := by
    by_contra! h
    have hh : z.val = 0 ∨ z.val = 1 := by omega
    exact hh.elim (fun e => n0 (Fin.ext e)) (fun e => n1 (Fin.ext e))
  refine ⟨⟨z.val-2,by have := z.isLt;omega⟩,?_⟩
  exact congrArg ρ (Fin.ext (Nat.sub_add_cancel hn))

theorem Level.different {G : Network} {S : Set Packing} (l : Level G S)
    {i j : Label} (h : G i j) : i ≠ j := by
  rintro rfl;exact l.irrefl _ h

theorem normalized {G : Network} {S : Set Packing} (l : Level G S)
    {w : Packing} (hw : w ∈ S) :
    ∃ R ∈ frames, ∃ ρ, Anchors (present R ρ w) ∧ Marked (projected (present R ρ w)) := by
  obtain ⟨a,b',p',q',ab',ap',aq',bp',bq',pq'⟩ := l.fork
  obtain ⟨b,p,q,ab,ap,aq,bp,bq,_,o1,o2⟩ :=
    sorted_triple w (G a) b' p' q' ab' ap' aq' bp' bq' pq'
  obtain ⟨j,ja,bj⟩ := l.another (l.symm ab)
  have hu := (l.good hw).1
  have eq (i k : Label) (h : G i k) : inner3 (w i) (w k) = cap :=
    (l.exact_edges w hw i k).mp h
  obtain ⟨R,hr,h0,h1,up,down⟩ := ordered_frame (hu a) (hu b) (hu p) (hu q)
    (eq _ _ ab) (eq _ _ ap) (eq _ _ aq) ((l.good hw).2 _ _ bp) o1 o2
  have wall : (project (act R (w j))).1 = Mesh.cPlus/Mesh.sigma := by
    apply wall_mark
    · rw [← h1,isometry hr,eq _ _ bj]
    · rw [← h0,isometry hr]; exact (l.good hw).2 _ _ ja.symm
  obtain ⟨ρ,r0,r1⟩ := anchor_order (l.different ab)
  have free (i : Label) (h0' : i ≠ a) (h1' : i ≠ b) :
      ∃ k, projected (present R ρ w) k = project (act R (w i)) := by
    obtain ⟨k,hk⟩ := in_free (ρ:=ρ) (by rwa [r0]) (by rwa [r1])
    exact ⟨k,by simp only [projected,present,hk]⟩
  obtain ⟨k,hk⟩ := free p (l.different ap).symm bp.symm
  obtain ⟨m,hm⟩ := free q (l.different aq).symm bq.symm
  obtain ⟨n,hn⟩ := free j ja (l.different bj).symm
  refine ⟨R,hr,ρ,⟨?_,?_⟩,⟨k,?_⟩,⟨m,?_⟩,⟨n,?_⟩⟩
  · simpa only [present,r0] using h0
  · simpa only [present,r1] using h1
  · rw [hk];exact up
  · rw [hm];exact down
  · rw [hn];exact wall

theorem representatives_exist : Representatives := by
  intro y hy
  obtain ⟨G,S,l,hsub⟩ := choose_network hy
  obtain ⟨w,hw⟩ := l.inhabited
  exact ⟨w,hsub hw,normalized l hw⟩

/-- This is the sole external hypothesis for the optimum and core
    statement. In particular it makes no reference to the optimal
    cosine, the exact realization, rigidity, or connected components. -/
theorem optimum_of_subdivision (trees : Subdivision) :
    ∃ (c : ℝ) (z : Packing), Realization c z ∧ z ∈ configs c ∧ OptimalCore c z :=
  reduce_to_marked_cover representatives_exist trees

end Tammes23.Example
