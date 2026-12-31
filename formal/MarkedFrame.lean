import AnchorFrame

/-! # The two arcs and the wall are compulsory

The two arc carriers are distinct. The wall carrier is not required
to be different from them. The frame may reverse orientation.
-/

noncomputable section
namespace Tammes23.Example
set_option maxHeartbeats 2000000

def Upper (x : V) := Mesh.ArcMark (project x) (1/2) ∧ 0 ≤ (project x).2
def Lower (x : V) := Mesh.ArcMark (project x) (17/20) ∧ (project x).2 ≤ 0

theorem sorted_triple (w : Packing) (N : Label → Prop) (b c d : Label)
    (hb : N b) (hc : N c) (hd : N d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ i j k, N i ∧ N j ∧ N k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      inner3 (w j) (w k) ≤ inner3 (w i) (w k) ∧ inner3 (w i) (w k) ≤ inner3 (w i) (w j) := by
  have cb := swap_pair (w c) (w b)
  have db := swap_pair (w d) (w b)
  have dc := swap_pair (w d) (w c)
  rcases le_total (inner3 (w b) (w c)) (inner3 (w b) (w d)) with h|h
  · rcases le_total (inner3 (w c) (w d)) (inner3 (w b) (w c)) with k|k
    · exact ⟨b,d,c,hb,hd,hc,bd,bc,cd.symm,by linarith,h⟩
    rcases le_total (inner3 (w c) (w d)) (inner3 (w b) (w d)) with t|t
    · exact ⟨d,b,c,hd,hb,hc,bd.symm,cd.symm,bc,by linarith,by linarith⟩
    · exact ⟨d,c,b,hd,hc,hb,cd.symm,bd.symm,bc.symm,by linarith,by linarith⟩
  · rcases le_total (inner3 (w c) (w d)) (inner3 (w b) (w d)) with k|k
    · exact ⟨b,c,d,hb,hc,hd,bc,bd,cd,k,h⟩
    rcases le_total (inner3 (w c) (w d)) (inner3 (w b) (w c)) with t|t
    · exact ⟨c,b,d,hc,hb,hd,bc.symm,cd,bd,by linarith,by linarith⟩
    · exact ⟨c,d,b,hc,hd,hb,cd,bc.symm,bd.symm,by linarith,by linarith⟩

theorem arc_sign {x r y s : ℝ} (v : x^2+r^2=1) (w : y^2+s^2=1)
    (xy : y ≤ x) (z : x*y+r*s ≤ y) (h : x ≤ 42/100) :
    ∃ k : ℝ, k^2=1 ∧ Upper (Mesh.sigma*x, k*(Mesh.sigma*r), Mesh.cPlus) ∧
      Lower (Mesh.sigma*y,k*(Mesh.sigma*s), Mesh.cPlus) := by
  obtain ⟨a,b,sign⟩ := Mesh.ordered_marks v w xy z h
  have choose : ∃ k : ℝ, k^2=1 ∧ 0 ≤ k*r ∧ k*s ≤ 0 := by
    rcases sign with sign|sign
    · exact ⟨1,by norm_num,by simpa using sign.1,by simpa using sign.2⟩
    · exact ⟨-1,by norm_num,by linarith [sign.1],by linarith [sign.2]⟩
  obtain ⟨k,kk,kr,ks⟩ := choose
  have vi : x^2+(k*r)^2=1 := by rw [mul_pow,kk,one_mul];exact v
  have wi : y^2+(k*s)^2=1 := by rw [mul_pow,kk,one_mul];exact w
  obtain ⟨p,p'⟩ := Mesh.projected_mark vi a
  obtain ⟨q,q'⟩ := Mesh.projected_mark wi b.le
  refine ⟨k,kk,?_,?_⟩
  · rw [mul_left_comm k Mesh.sigma r]
    exact ⟨p,p'.symm ▸ mul_nonneg Mesh.radius_pos.le kr⟩
  · rw [mul_left_comm k Mesh.sigma s]
    exact ⟨q,q'.symm ▸ mul_nonpos_of_nonneg_of_nonpos Mesh.radius_pos.le ks⟩

theorem ordered_frame {a b p q : V} (ha : sq3 a = 1) (hb : sq3 b = 1)
    (hp : sq3 p = 1) (hq : sq3 q = 1)
    (ab : inner3 a b = cap) (ap : inner3 a p = cap) (aq : inner3 a q = cap)
    (bp : inner3 b p ≤ cap) (order1 : inner3 p q ≤ inner3 b q)
    (order2 : inner3 b q ≤ inner3 b p) :
    ∃ R ∈ frames, act R a = north ∧ act R b = east ∧ Upper (act R p) ∧ Lower (act R q) := by
  let R := forAnchor a b 1
  have tag : R ∈ frames ∧ act R a = north ∧ act R b = east :=
    anchor_images ha hb ab (by norm_num)
  obtain ⟨hr,an,be⟩ := tag
  have uv (v : V) (hu : sq3 v = 1) (hv : inner3 a v = cap) :
      ∃ x r : ℝ, act R v = (Mesh.sigma*x,Mesh.sigma*r,Mesh.cPlus) ∧ x^2+r^2=1 := by
    apply circle_xy
    · rw [← an,isometry hr,hv]
    · unfold sq3;rw [isometry hr];exact hu
  obtain ⟨x,r,ep,v⟩ := uv p hp ap
  obtain ⟨y,s,eq,w⟩ := uv q hq aq
  have hi := isometry hr b p
  have hj := isometry hr b q
  have hk := isometry hr p q
  rw [be,ep] at hi
  rw [be,eq] at hj
  rw [ep,eq] at hk
  have hcap : cap = Mesh.cPlus := by norm_num [cap,Mesh.cPlus]
  have bound : x ≤ 42/100 := Mesh.dot_upper (hi.trans_le (bp.trans_eq hcap))
  have hs := pow_pos Mesh.sigma_pos 2
  simp only [east,inner3] at hi hj hk
  unfold inner3 at order1 order2
  have xy : y ≤ x := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hi,hj,order2]
  have z : x*y+r*s ≤ y := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hj,hk,order1]
  obtain ⟨k,kk,top,bot⟩ := arc_sign v w xy z bound
  obtain ⟨hr',an',be'⟩ := anchor_images ha hb ab kk
  refine ⟨_,hr',an',be',?_,?_⟩
  · rw [flip_image,show act (forAnchor a b 1) p = _ from ep];exact top
  · rw [flip_image,show act (forAnchor a b 1) q = _ from eq];exact bot

theorem wall_mark {x : V} (h : inner3 east x = cap) (hn : inner3 north x ≤ cap) :
    (project x).1 = Mesh.cPlus/Mesh.sigma := by
  have hcap : cap = Mesh.cPlus := by norm_num [cap,Mesh.cPlus]
  have hz : 0 < 1-x.2.2 := by
    have hc := cap_lt
    simp only [inner3,north,zero_mul,one_mul,zero_add] at hn
    linarith
  rw [hcap] at h
  simp only [east,inner3] at h
  rw [project,div_eq_div_iff hz.ne' Mesh.sigma_pos.ne']
  linarith

end Tammes23.Example
