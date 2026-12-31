import MeshProof
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card

/-!
# From a spherical tuple to a rank in the exhaustive search

The recursive unranking takes the block of subsets containing the next
index before the block omitting it. This is the lexicographic order of
increasing sequences used in the integer replay. Only coverage is needed.
-/

noncomputable section
namespace Tammes23.Mesh

def accumulate (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => accumulate n j * (n+1-(j+1)) / (j+1)

theorem accumulate_choose (n k : ℕ) : accumulate n k = n.choose k := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih =>
    rw [accumulate,ih, Nat.add_sub_add_right, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

def block (n k : ℕ) : ℕ := if k > n then 0 else accumulate n (min k (n-k))

theorem block_choose (n k : ℕ) : block n k = n.choose k := by
  unfold block
  split
  next h => exact (Nat.choose_eq_zero_of_lt h).symm
  next h =>
    rw [accumulate_choose]
    rcases le_total k (n-k) with hm | hm
    · rw [min_eq_left hm]
    · rw [min_eq_right hm, Nat.choose_symm (not_lt.mp h)]

def unpack (lo : ℕ) : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | _+1, 0, _ => ∅
  | n+1, k+1, r =>
    if r < block n k then insert lo (unpack (lo+1) n k r)
    else unpack (lo+1) n (k+1) (r-block n k)

theorem rank_exists (n lo k : ℕ) (s : Finset ℕ) (hc : s.card = k)
    (h : ∀ x ∈ s, lo ≤ x ∧ x < lo+n) :
    ∃ r < n.choose k, unpack lo n k r = s := by
  induction n generalizing lo k s with
  | zero =>
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx; obtain ⟨h₁,h₂⟩ := h x hx; omega
    subst s; simp at hc; subst k; exact ⟨0, by decide, rfl⟩
  | succ n ih =>
    cases k with
    | zero =>
      have he := Finset.card_eq_zero.mp hc
      subst s; exact ⟨0,by simp,rfl⟩
    | succ k =>
      rw [Nat.choose_succ_succ]
      by_cases hmem : lo ∈ s
      · have hc' : (s.erase lo).card = k := by
          rw [Finset.card_erase_of_mem hmem, hc, Nat.add_sub_cancel]
        obtain ⟨r,hr,he⟩ := ih (lo+1) k (s.erase lo) hc' (by
          intro x hx
          obtain ⟨hn,hx'⟩ := Finset.mem_erase.mp hx
          obtain ⟨h₁,h₂⟩ := h x hx'
          omega)
        refine ⟨r,by omega,?_⟩
        rw [unpack,block_choose,if_pos hr,he,Finset.insert_erase hmem]
      · obtain ⟨r,hr,he⟩ := ih (lo+1) (k+1) s hc (by
          intro x hx
          have hn : x ≠ lo := by rintro rfl; contradiction
          obtain ⟨h₁,h₂⟩ := h x hx
          omega)
        refine ⟨n.choose k + r,Nat.add_lt_add_left hr _,?_⟩
        rw [unpack,block_choose,if_neg (by omega),Nat.add_sub_cancel_left,he]

theorem total_roots : Nat.choose 28 21 = 1184040 := by
  rw [← block_choose]
  decide +kernel

def occupied (f : Fin 21 → Fin 28) : Finset ℕ :=
  Finset.univ.image (fun i => (f i).val)

theorem choose_root (f : Fin 21 → Fin 28) (hf : Function.Injective f) :
    ∃ r < 1184040, unpack 0 28 21 r = occupied f := by
  have hg : Function.Injective (fun i => (f i).val) := fun _ _ h => hf (Fin.ext h)
  rw [← total_roots]
  apply rank_exists
  · simp [occupied,Finset.card_image_of_injective _ hg]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Nat.zero_le _,(f i).isLt⟩

theorem residue_partition (r m : ℕ) (hm : 0 < m) :
    r % m < m ∧ r = r % m + m*(r/m) := ⟨Nat.mod_lt _ hm,(Nat.mod_add_div _ _).symm⟩

theorem covered_root (y : Fin 21 → V) (hu : ∀ i, inner3 (y i) (y i) = 1)
    (hn : ∀ i, inner3 (0,0,1) (y i) ≤ cPlus) (he : ∀ i, inner3 (sigma,0,cPlus) (y i) ≤ cPlus)
    (hp : ∀ i j, i ≠ j → inner3 (y i) (y j) ≤ cPlus) :
    ∃ r < 1184040, ∃ f : Fin 21 → Fin 28, Function.Injective f ∧
      unpack 0 28 21 r = occupied f ∧
      ∀ i, Contains point (polygons.get (f i)) (project (y i)) := by
  obtain ⟨f,hf,ha⟩ := placement y hu hn he hp
  obtain ⟨r,hr,heq⟩ := choose_root f hf
  exact ⟨r,hr,f,hf,heq,ha⟩

end Tammes23.Mesh
