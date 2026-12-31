import Winding
import Mathlib.Data.List.Permutation

/-! # Cancellation of interior edges and localization in a mesh triangle -/

noncomputable section
namespace Tammes23.Mesh

abbrev Edge := ℕ × ℕ
abbrev Tri := ℕ × ℕ × ℕ

def verts (t : Tri) : Fin 3 → ℕ := triple t.1 t.2.1 t.2.2
def edges (t : Tri) : List Edge := [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]
def flip (e : Edge) : Edge := (e.2,e.1)
def turn (x : ℕ → P) (t : Tri) : ℝ := area (x t.1) (x t.2.1) (x t.2.2)
def winding (x : ℕ → P) (p d : P) (e : Edge) : ℤ :=
  flux d (diff (x e.1) p) (diff (x e.2) p)

theorem as_triple (x : ℕ → P) (t : Tri) :
    (fun i => x (verts t i)) = triple (x t.1) (x t.2.1) (x t.2.2) := by
  funext i
  fin_cases i <;> simp [verts,triple]

theorem opposite_edge_sum (x : ℕ → P) (p d : P) (pairs : List Edge) :
    ((pairs ++ pairs.map flip).map (winding x p d)).sum = 0 := by
  have h (e : Edge) : winding x p d (flip e) = -winding x p d e :=
    reverse_flux _ _ _
  rw [List.map_append,List.sum_append]
  induction pairs with
  | nil => simp
  | cons e s ih =>
    simp only [List.map_cons,List.sum_cons,h]
    linarith

theorem nonneg_rim (x : ℕ → P) (p d : P) (rim : List Edge)
    (h : ∀ e ∈ rim, 0 < face p (x e.1) (x e.2)) :
    0 ≤ (rim.map (winding x p d)).sum := by
  induction rim with
  | nil => simp
  | cons e s ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (exterior_flux (h e (by simp))) (ih (fun i hi => h i (by simp [hi])))

theorem sum_zeros (ts : List Tri) (g : Edge → ℤ)
    (hz : ∀ t ∈ ts, ((edges t).map g).sum = 0) :
    ((ts.flatMap edges).map g).sum = 0 := by
  induction ts with
  | nil => simp
  | cons t s ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,hz t (by simp),zero_add]
    exact ih (fun j hj => hz j (by simp [hj]))

/-- No nondegeneracy of p relative to internal edges or vertices is assumed. -/
theorem chain_cover (x : ℕ → P) (p : P) (ts : List Tri) (rim pairs : List Edge)
    (hn : rim ≠ []) (hc : (ts.flatMap edges).Perm (rim ++ (pairs ++ pairs.map flip)))
    (ht : ∀ t ∈ ts, 0 < turn x t)
    (hr : ∀ e ∈ rim, 0 < face p (x e.1) (x e.2)) :
    ∃ t ∈ ts, ∃ w : Fin 3 → ℝ, Mean w (fun i => x (verts t i)) p := by
  cases rim with
  | nil => contradiction
  | cons e rest =>
    let d := diff (x e.1) p
    let g := winding x p d
    have hr0 : g e = 1 := unit_flux (hr e (by simp))
    have tail : 0 ≤ (rest.map g).sum :=
      nonneg_rim x p d rest (fun i hi => hr i (by simp [hi]))
    have hsum := (hc.map g).sum_eq
    rw [List.map_append,List.sum_append,opposite_edge_sum,List.map_cons,List.sum_cons,hr0] at hsum
    by_contra! hbad
    have zero (t : Tri) (h : t ∈ ts) : ((edges t).map g).sum = 0 := by
      by_contra hne
      have nz : loop3 d (diff (x t.1) p) (diff (x t.2.1) p) (diff (x t.2.2) p) ≠ 0 := by
        simpa [edges,g,winding,loop3,add_assoc] using hne
      obtain ⟨w,hw⟩ := triangle_mean (ht t h) nz
      apply hbad t h w
      rwa [as_triple]
    linarith [sum_zeros ts g zero]

end Tammes23.Mesh
