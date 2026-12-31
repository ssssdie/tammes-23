import GridRim

/-!
# A finite certificate for single occupancy of a closed cover

Triangle fans are used only to certify coverage. An assignment to a cell
can use any three of its vertices, in any order, with arbitrary real
convex weights. The permitted points can lie on edges or corners.
-/

noncomputable section
namespace Tammes23.Mesh
open Grid

structure Cell where
  ids : List ℕ
  lo : Pt
  hi : Pt

def fan (cell : Cell) : List Tri :=
  match cell.ids with
  | [] => []
  | a :: rest => (rest.zip rest.tail).map (fun e => (a,e))

theorem vertex_mem {cell : Cell} {t : Tri} (ht : t ∈ fan cell) (i : Fin 3) :
    verts t i ∈ cell.ids := by
  unfold fan at ht
  cases hv : cell.ids with
  | nil => simp [hv] at ht
  | cons a rest =>
    rw [hv] at ht
    obtain ⟨⟨b,c⟩,hbc,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hb,hc⟩ := List.of_mem_zip hbc
    have hd := List.mem_of_mem_tail hc
    fin_cases i <;> simp [verts, triple, hb, hd]

abbrev Inside (l h v : Pt) : Prop :=
  l.1 ≤ v.1 ∧ v.1 ≤ h.1 ∧ l.2 ≤ v.2 ∧ v.2 ≤ h.2

abbrev Safe (v : ℕ → Pt) (cell : Cell) : Prop :=
  ∀ i ∈ cell.ids, Inside cell.lo cell.hi (v i) ∧
    ∀ j ∈ cell.ids, 429*M^2 ≤
      100000*(pair K S M (v i) (v j) - penalty K S M (v i) cell.hi cell.lo)

def Contains (v : ℕ → Pt) (cell : Cell) (p : P) : Prop :=
  ∃ labels : Fin 3 → ℕ, (∀ i, labels i ∈ cell.ids) ∧
    ∃ w : Fin 3 → ℝ, Mean w (fun i => loc v (labels i)) p

theorem in_box {l u a : Pt} (h : Inside l u a) :
    InBox (liftPt M l) (liftPt M u) (liftPt M a) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  simp only [InBox,liftPt]
  refine ⟨?_,?_,?_,?_⟩ <;> apply div_le_div_of_nonneg_right _ mr_pos.le <;>
    exact_mod_cast (by assumption)

theorem positive_score {a b l u : Pt}
    (h : 429*M^2 ≤ 100000*(pair K S M a b - penalty K S M a u l)) :
    (429:ℝ)/100000 ≤ score ((K:ℝ)/S) (liftPt M a) (liftPt M b) -
      correction ((K:ℝ)/S) (liftPt M a) (dsq (liftPt M u) (liftPt M l)) := by
  have hi : (429:ℝ)*(M:ℝ)^2 ≤
      100000*((pair K S M a b - penalty K S M a u l : ℤ):ℝ) := by exact_mod_cast h
  have hm := mr_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ)^2)
  exact le_trans (by linarith only [hi]) (forward (K:=K) s_pos m_pos a b u l)

theorem single {v : ℕ → Pt} {cell : Cell} {p q : P}
    (hs : Safe v cell) (hp : Contains v cell p) (hq : Contains v cell q)
    (hd : Domain q) : cPlus < inner3 (stereo p) (stereo q) := by
  obtain ⟨ip,hp',w,hw⟩ := hp
  obtain ⟨iq,hq',z,hz⟩ := hq
  exact separated_pair_excluded hw hz (fun j => in_box (hs _ (hq' j)).1)
    threshold_lt k_lo hd.1 (by norm_num : (0:ℝ) < 429/100000)
    (fun i j => positive_score ((hs _ (hp' i)).2 _ (hq' j)))

def put (a : Edge) : List Edge → List Edge
  | [] => [a]
  | b :: tail =>
    if 100*a.1+a.2 ≤ 100*b.1+b.2 then a :: b :: tail else b :: put a tail

def orderEdges : List Edge → List Edge
  | [] => []
  | a :: tail => put a (orderEdges tail)

theorem put_perm (a : Edge) (b : List Edge) : (put a b).Perm (a :: b) := by
  induction b with
  | nil => exact List.Perm.refl _
  | cons e t ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    · exact (ih.cons e).trans (List.Perm.swap _ _ _)

theorem order_perm (a : List Edge) : (orderEdges a).Perm a := by
  induction a with
  | nil => exact List.Perm.refl _
  | cons e t ih => exact (put_perm _ _).trans (ih.cons e)

theorem sort_check {a b : List Edge}
    (h : orderEdges a = orderEdges b) : a.Perm b := by
  have ha := order_perm a
  rw [h] at ha
  exact ha.symm.trans (order_perm b)

theorem mesh_covers {v : ℕ → Pt} {cells : List Cell} {rim pairs : List Edge}
    (hn : rim ≠ [])
    (hc : ((cells.flatMap fan).flatMap edges).Perm (rim ++ (pairs ++ pairs.map flip)))
    (ht : ∀ t ∈ cells.flatMap fan, 0 < orient v t)
    (hr : ∀ e ∈ rim, RimTest (v e.1) (v e.2))
    {p : P} (hp : Domain p) :
    ∃ i : Fin cells.length, Contains v (cells.get i) p := by
  obtain ⟨t,hm,w,hw⟩ := chain_cover (loc v) p (cells.flatMap fan) rim pairs hn hc
    (fun t h => turn_positive (ht t h)) (fun e h => exterior_left hp (hr e h))
  obtain ⟨cell,hc',hmem⟩ := List.mem_flatMap.mp hm
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc'
  exact ⟨i, by rw [hi]; exact ⟨verts t,vertex_mem hmem,w,hw⟩⟩

theorem distinct_cells {v : ℕ → Pt} {cells : List Cell}
    (cover : ∀ p, Domain p → ∃ i : Fin cells.length, Contains v (cells.get i) p)
    (safety : ∀ cell ∈ cells, Safe v cell)
    {ι : Type*} (y : ι → V) (hu : ∀ i, inner3 (y i) (y i) = 1)
    (hn : ∀ i, inner3 (0,0,1) (y i) ≤ cPlus) (he : ∀ i, inner3 (sigma,0,cPlus) (y i) ≤ cPlus)
    (hp : ∀ i j, i ≠ j → inner3 (y i) (y j) ≤ cPlus) :
    ∃ f : ι → Fin cells.length, Function.Injective f ∧
      ∀ i, Contains v (cells.get (f i)) (project (y i)) := by
  have hh (i : ι) := project_domain (y i) (hu i) (hn i) (he i)
  choose f h using fun i => cover _ (hh i).1
  refine ⟨f,?_,h⟩
  intro i j hij
  by_contra hne
  have h' := h i
  rw [hij] at h'
  have hbad := single (safety _ (List.get_mem _ _)) h' (h j) (hh j).1
  rw [(hh i).2,(hh j).2] at hbad
  exact (not_lt.mpr (hp i j hne)) hbad

end Tammes23.Mesh
