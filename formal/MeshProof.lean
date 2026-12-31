import MeshData

/-!
# The actual 28-cell cover at 0.7228469849

These finite computations use kernel reduction. The proof of the last
theorem takes arbitrary real unit vectors, not rounded sample positions.
-/

noncomputable section
namespace Tammes23.Mesh

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem mesh_size : table.length = 76 ∧ polygons.length = 28 ∧
    (polygons.flatMap fan).length = 118 ∧ boundary.length = 32 ∧
    interior.length = 161 := by decide +kernel

theorem nonempty_boundary : boundary ≠ [] := by decide +kernel

theorem edge_permutation :
    ((polygons.flatMap fan).flatMap edges).Perm
      (boundary ++ (interior ++ interior.map flip)) := by
  apply sort_check
  decide +kernel

theorem positive_triangles : ∀ t ∈ polygons.flatMap fan, 0 < orient point t := by
  decide +kernel

theorem exterior_tests : ∀ e ∈ boundary, RimTest (point e.1) (point e.2) := by
  decide +kernel

theorem safe_polygons : ∀ cell ∈ polygons, Safe point cell := by
  decide +kernel

theorem disk_covered (p : P) (hp : Domain p) :
    ∃ i : Fin polygons.length, Contains point (polygons.get i) p :=
  mesh_covers nonempty_boundary edge_permutation positive_triangles exterior_tests hp

/-- The 21 non-anchor directions admit a placement in 21 different cells. -/
theorem placement (y : Fin 21 → V) (hu : ∀ i, inner3 (y i) (y i) = 1)
    (hn : ∀ i, inner3 (0,0,1) (y i) ≤ cPlus) (he : ∀ i, inner3 (sigma,0,cPlus) (y i) ≤ cPlus)
    (hp : ∀ i j, i ≠ j → inner3 (y i) (y j) ≤ cPlus) :
    ∃ f : Fin 21 → Fin 28, Function.Injective f ∧
      ∀ i, Contains point (polygons.get (f i)) (project (y i)) :=
  distinct_cells disk_covered safe_polygons y hu hn he hp

end Tammes23.Mesh
