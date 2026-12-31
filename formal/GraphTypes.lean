import CoreWalks

/-! # The seven graphs are rigid and pairwise nonisomorphic -/

namespace Tammes23.Chamber
open Finset
open Example (Axis Site)
set_option maxHeartbeats 1900000

def Preserves (s t : Mask) (e : Equiv.Perm Slot) :=
  ∀ i j, graph s i j = graph t (e i) (e j)

theorem restrict_core {e : Equiv.Perm Slot} (hf : e none=none) :
    ∃ r : Equiv.Perm Site, ∀ i, e (some i)=some (r i) := by
  have exists_site (i : Site) : ∃ j, e (some i)=some j := by
    cases eq : e (some i) with
    | none => exact False.elim (Option.some_ne_none _ (e.injective (eq.trans hf.symm)))
    | some j => exact ⟨j,rfl⟩
  choose r hr using exists_site
  have h1 : Function.Injective r := by
    intro i j h
    have he : e (some i) = e (some j) := by rw [hr,hr,h]
    exact Option.some.inj (e.injective he)
  have h2 : Function.Surjective r := by
    intro j
    obtain ⟨i,hi⟩ := e.surjective (some j)
    cases i with
    | none => rw [hf] at hi; contradiction
    | some i => exact ⟨i,Option.some.inj ((hr i).symm.trans hi)⟩
  exact ⟨Equiv.ofBijective r ⟨h1,h2⟩,hr⟩

theorem reads_link (s : Mask) (i : Axis) : links s (support i)=true ↔ i ∈ s := by
  rw [links,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,he⟩
    exact (support_order _ _ he).symm ▸ hj
  · exact fun h => ⟨i,h,rfl⟩

theorem seven_distinct {s t : Mask} (hs : s ∈ patterns) (ht : t ∈ patterns)
    {e : Equiv.Perm Slot} (h : Preserves s t e) : (∀ i, e i=i) ∧ s=t := by
  have hf : e none = none := by
    apply (is_free ht _).mp
    rw [← count_preserved e h (w:=fun _ => 1) (fun _ => rfl)]
    exact free_degree s hs
  obtain ⟨r,hr⟩ := restrict_core hf
  have adj_ok (i j : Site) : adj i j = adj (r i) (r j) := by
    have hh := h (some i) (some j)
    rw [hr,hr] at hh
    exact hh
  have fixed (i : Slot) : e i = i := by
    cases i with
    | none => exact hf
    | some i => rw [hr,rigid r adj_ok]
  refine ⟨fixed,?_⟩
  ext i
  have he := h none (some (support i))
  rw [fixed,fixed] at he
  rw [← reads_link s,← reads_link t]
  exact iff_of_eq (congrArg (fun b => b=true) he)

noncomputable section

def zeros (u : Bary) := univ.filter (fun i => u.val i=0)

theorem zero_mem (u : Bary) (i : Axis) : i ∈ zeros u ↔ u.val i=0 := by
  simp [zeros]

theorem zeros_proper (u : Bary) : zeros u ∈ patterns := by
  rw [masks.2]
  intro h
  have all (i : Axis) : u.val i=0 := (zero_mem _ _).mp (by rw [h]; exact mem_univ _)
  have eq := u.property.2
  simp [all] at eq

theorem all_zeros {s : Mask} (hs : s ∈ patterns) : ∃ u : Bary, zeros u=s := by
  have hn := (masks.2 s).mp hs
  have hv : ∃ j, j ∉ s := by
    by_contra! h
    exact hn (eq_univ_of_forall h)
  obtain ⟨j,hj⟩ := hv
  let f (i : Axis) : ℝ := if i∈s then 0 else 1
  have pos (i : Axis) : 0 ≤ f i := by unfold f;split <;> norm_num
  have hp : 0 < ∑ i, f i := lt_of_lt_of_le (by simp [f,hj] : 0 < f j)
    (single_le_sum (f:=f) (fun i _ => pos i) (mem_univ j))
  let u : Bary := ⟨fun i => f i/(∑ k, f k),fun i => div_nonneg (pos i) hp.le,by
    rw [← Example.divide_sum];exact div_self hp.ne'⟩
  refine ⟨u,?_⟩
  ext i
  rw [zero_mem]
  change f i/(∑ k, f k)=0 ↔ i∈s
  rw [div_eq_zero_iff]
  simp [f,hp.ne']

end
end Tammes23.Chamber
