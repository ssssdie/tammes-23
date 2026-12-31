import StarOrder

/-! # The 98 remaining faces form the join of the square and pentagon

Bits 0,1 are opposite vertices of the square; so are bits 2,3. Bits 4--8
are the five vertices of the pentagon in cyclic order. A tetrahedron of
the join is an edge of the square together with an edge of the pentagon.
-/

namespace Tammes23.Stars
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

def atoms : List ℕ :=
  let u := edge 0 12
  [edge 4 11, u ||| edge 4 7, edge 8 13, spokes 19, u ||| edge 1 2,
   u ||| edge 2 3, u ||| edge 2 6, u ||| edge 2 10, spokes 12]

def faceCode (m : ℕ) : ℕ :=
  atoms.zipIdx.foldr (fun (a,i) s => if a &&& m == a then (2^i) ||| s else s) 0

def tetrahedra : List ℕ := [0,1].flatMap fun a => [2,3].flatMap fun b =>
  (List.range 5).map fun t => 2^a ||| 2^b ||| 2^(4+t) ||| 2^(4+(t+1)%5)

def joinFaces := (List.range 512).filter fun f =>
  f != 0 && tetrahedra.any fun g => (f &&& g) == f

theorem atom_labels : atoms.length = 9 ∧
    ∀ a ∈ atoms, a ∈ finalMasks ∧ ∀ b ∈ finalMasks, b &&& a = b → a = b := by
  decide +kernel

theorem join_sizes : tetrahedra.length = 20 ∧ joinFaces.length = 98 := by decide +kernel

theorem join_comparison :
    radix 9 (finalMasks.map faceCode) = radix 9 joinFaces := by decide +kernel

theorem join_permutation : (finalMasks.map faceCode).Perm joinFaces := by
  have h := radix_perm 9 (finalMasks.map faceCode)
  rw [join_comparison] at h
  exact h.symm.trans (radix_perm _ _)

theorem all_faces (x : ℕ) :
    x ∈ joinFaces ↔ ∃ m ∈ finalMasks, faceCode m = x :=
  join_permutation.mem_iff.symm.trans List.mem_map

theorem order_test : ∀ x ∈ finalMasks, ∀ y ∈ finalMasks,
    ((x &&& y) == x) = ((faceCode x &&& faceCode y) == faceCode x) := by
  decide +kernel

theorem order_equivalence {x y : ℕ} (hx : x ∈ finalMasks) (hy : y ∈ finalMasks) :
    x &&& y = x ↔ faceCode x &&& faceCode y = faceCode x := by
  have h := order_test x hx y hy
  exact iff_of_eq (by simpa only [beq_iff_eq] using congrArg (fun b => b = true) h)

theorem face_injective {x y : ℕ} (hx : x ∈ finalMasks) (hy : y ∈ finalMasks)
    (h : faceCode x = faceCode y) : x = y := by
  have h₁ := (order_equivalence hx hy).mpr (by simp [h])
  have h₂ := (order_equivalence hy hx).mpr (by simp [h])
  exact h₁.symm.trans ((Nat.and_comm _ _).trans h₂)

end Tammes23.Stars
