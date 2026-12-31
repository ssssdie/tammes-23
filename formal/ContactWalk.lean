import ContactCut

/-! # A short nonbacktracking walk if every vertex has degree two

Only an initial stretch of a cycle is needed. A repeat at its first
vertex would give a cut without a contact. At all other vertices
the predecessor and successor exhaust the neighbors.
-/

noncomputable section
namespace Tammes23.Example
open Set
set_option maxHeartbeats 1600000

def Fork (G : Network) :=
  ∃ a b c d, G a b ∧ G a c ∧ G a d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
def Thin (G : Network) :=
  ∀ a b c, G a b → G a c → b ≠ c → ∀ d, G a d → d=b ∨ d=c

theorem thin_of_no_fork {G : Network} (hf : ¬ Fork G) : Thin G := by
  intro a b c hab hac ne d had
  by_contra! h
  exact hf ⟨a,b,c,d,hab,hac,had,ne,h.1.symm,h.2.symm⟩

def walk (u : Label → Label → Label) (a b : Label) : ℕ → Label
  | 0 => a
  | 1 => b
  | n+2 => u (walk u a b n) (walk u a b (n+1))

structure Steps (G : Network) (v : ℕ → Label) : Prop where
  adj : ∀ i, G (v i) (v (i+1))
  skip : ∀ i, v i ≠ v (i+2)

def UniqueTo (v : ℕ → Label) (n : ℕ) := ∀ i ≤ n, ∀ j ≤ n, v i = v j → i=j

variable {G : Network} {S : Set Packing} {v : ℕ → Label}

theorem Level.walk_from (l : Level G S) {a b : Label} (hab : G a b) :
    ∃ v, Steps G v ∧ v 0=a ∧ v 1=b := by
  classical
  have next (p q : Label) : ∃ r, G p q → G q r ∧ p ≠ r := by
    by_cases h : G p q
    · obtain ⟨r,hr,he⟩ := l.another (l.symm h)
      exact ⟨r,fun _ => ⟨he,hr.symm⟩⟩
    · exact ⟨p,fun he => False.elim (h he)⟩
  choose u hu using next
  let v := walk u a b
  have adj (i : ℕ) : G (v i) (v (i+1)) := by
    induction i with
    | zero => exact hab
    | succ i ih => exact (hu _ _ ih).1
  exact ⟨v,⟨adj,fun i => (hu _ _ (adj i)).2⟩,rfl,rfl⟩

theorem Steps.neighbors (st : Steps G v) (l : Level G S) (thin : Thin G)
    {k : ℕ} (hk : 0 < k) {q : Label} (hq : G (v k) q) :
    q = v (k-1) ∨ q = v (k+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact thin _ _ _ (l.symm (st.adj k)) (st.adj (k+1)) (st.skip k) q hq

theorem missing_label (v : ℕ → Label) (n : ℕ) (hn : n < 22) :
    ∃ a, a ∉ v '' Iic n := by
  classical
  by_contra! bad
  have h : Finset.univ ⊆ (Finset.range (n+1)).image v := by
    intro a _
    obtain ⟨k,hk,rfl⟩ := bad a
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩
  have le := (Finset.card_le_card h).trans Finset.card_image_le
  simp [Label] at le
  omega

theorem Steps.no_return (st : Steps G v) (l : Level G S) (thin : Thin G)
    {n : ℕ} (hn : n < 22) (hu : UniqueTo v n) : v (n+1) ≠ v 0 := by
  intro eq
  have neq (i : ℕ) : v i ≠ v (i+1) := by
    intro h
    have he := st.adj i
    rw [h] at he
    exact l.irrefl _ he
  have hn' : 2 ≤ n := by
    by_contra! small
    have cases : n=0 ∨ n=1 := by omega
    rcases cases with rfl|rfl
    · exact neq 0 eq.symm
    · exact st.skip 0 eq.symm
  obtain ⟨a,ha⟩ := missing_label v n hn
  obtain ⟨p,⟨k,hk,rfl⟩,q,hq,he⟩ :=
    l.cut (v '' Iic n) ha (show v 0 ∈ v '' Iic n from ⟨0,Nat.zero_le _,rfl⟩)
  change k ≤ n at hk
  have bad (i : ℕ) (hi : i ≤ n) : q ≠ v i := fun h => hq ⟨i,hi,h.symm⟩
  by_cases hz : k=0
  · subst k
    have adj : G (v 0) (v n) := by rw [← eq]; exact l.symm (st.adj n)
    have hn1 : v 1 ≠ v n := fun h => by have := hu 1 (by omega) n le_rfl h; omega
    exact (thin _ _ _ (st.adj 0) adj hn1 _ he).elim (bad 1 (by omega)) (bad n le_rfl)
  rcases st.neighbors l thin (by omega) he with h|h
  · exact bad _ (by omega) h
  · by_cases hkn : k=n
    · subst k; exact bad 0 (by omega) (h.trans eq)
    · exact bad _ (by omega) h

theorem Steps.unique (st : Steps G v) (l : Level G S) (thin : Thin G)
    (n : ℕ) (hn : n ≤ 22) : UniqueTo v n := by
  induction n with
  | zero => intro i hi j hj _;omega
  | succ n ih =>
    have hu := ih (by omega)
    have fresh (k : ℕ) (hk : k ≤ n) : v (n+1) ≠ v k := by
      intro eq
      by_cases hz : k=0
      · subst k; exact st.no_return l thin (by omega) hu eq
      by_cases hl : k=n
      · subst k
        have h := st.adj n
        rw [eq] at h
        exact l.irrefl _ h
      have adj : G (v k) (v n) := by rw [← eq];exact l.symm (st.adj n)
      rcases st.neighbors l thin (by omega) adj with h|h
      · have := hu _ le_rfl _ (by omega) h
        omega
      · have he := hu _ le_rfl _ (by omega) h
        have hb := st.skip k
        rw [show k+2 = n+1 by omega] at hb
        exact hb eq.symm
    intro i hi j hj he
    by_cases a : i=n+1
    · subst i; by_contra h; exact fresh j (by omega) he
    by_cases b : j=n+1
    · subst j; exact False.elim (fresh i (by omega) he.symm)
    exact hu _ (by omega) _ (by omega) he

end Tammes23.Example
