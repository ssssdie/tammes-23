import StarProof

/-! # Connecting the independently enumerated masks to the reduction data -/

namespace Tammes23.Stars
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

def low (i a : ℕ) := !a.testBit i

def radix : ℕ → List ℕ → List ℕ
  | 0, s => s
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a :: b :: s =>
    let t := a :: b :: s
    radix n (t.filter (low n)) ++ radix n (t.filter fun x => !low n x)

theorem radix_perm (n : ℕ) (s : List ℕ) : (radix n s).Perm s := by
  induction n generalizing s with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    match s with
    | [] => exact List.Perm.refl _
    | [_] => exact List.Perm.refl _
    | a :: b :: t =>
      rw [radix]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm (low n) _)

theorem same_masks : radix 43 patterns = radix 43 witnessMasks := by decide +kernel

theorem pattern_perm : patterns.Perm witnessMasks := by
  have h := radix_perm 43 patterns
  rw [same_masks] at h
  exact h.symm.trans (radix_perm _ _)

theorem sorted_masks : (radix 43 witnessMasks).IsChain (· < ·) := by decide +kernel

theorem distinct_patterns : patterns.Nodup := by
  have h := (List.isChain_iff_pairwise.mp sorted_masks).nodup
  exact (pattern_perm.trans (radix_perm 43 _).symm).nodup_iff.mpr h

theorem exact_census (x : ℕ) : x ∈ witnessMasks ↔
    x &&& (2^43-1) = x ∧ (∀ r ∈ rules, x &&& r.scope ∈ r.choices) ∧ allowed x = true :=
  pattern_perm.mem_iff.symm.trans (exact_criterion x)

end Tammes23.Stars
