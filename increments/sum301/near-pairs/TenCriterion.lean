import TenGrowth
import Displacement

/-!
# A sharp one-subsequence test using only near pairs of attained values

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
No separate lower bound on the density or count is assumed.
-/

namespace Sum301.TenPairs
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy
open Sum301.BlockApproximation Sum301.Crossings
open scoped Classical

/-- Ordered pairs x < y with x below the decimal cutoff and 1 ≤ y-x ≤ 10.
Only a subsequence attaining the sharp asymptotic upper bound is needed. -/
def Test (a : ℕ → ℕ) : Prop :=
  ∀ L N : ℕ, ∃ n ≥ N, (L*10^n)*pairs a n ≤ (10*L+1)*(H a n)^2

/-- For every fixed list of the first 10 shifts, all but o(10^n)
of their possible pairs based at an attained value are present. -/
theorem pair_defect {a : ℕ → ℕ} (ha : IsLexEarliest a) (K : ℕ) :
    ∃ N, ∀ n ≥ N, K*(10*H a n) ≤ K*pairs a n + 10^n := by
  obtain ⟨C,hC⟩ := shift_stability ha (10*K)
  refine ⟨C*11,?_⟩
  intro n hn
  have each (d : ℕ) (hd : d ∈ Finset.range 10) :
      10*K*H a n ≤ 10*K*(starts a n d).card + 10^n := by
    have lt := Finset.mem_range.mp hd
    have bnd : C*(d+1+1) ≤ 10^n :=
      (Nat.mul_le_mul_left C (show d+1+1 ≤ 11 by omega)).trans
        (hn.trans (Nat.lt_pow_self (by decide : 1 < 10)).le)
    let bad := (Finset.range (10^n)).filter fun x =>
      (∃ i, a i=x) ∧ ∀ i, a i ≠ x+(d+1)
    have few : 10*K*bad.card ≤ 10^n := hC _ _ bnd
    have sub : termsBelow a n ⊆ starts a n d ∪ bad := by
      intro x hx
      by_cases e : ∃ i, a i=x+(d+1)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,e⟩)
      obtain ⟨l,g⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨l,g,fun i eq => e ⟨i,eq⟩⟩)
    have b : H a n ≤ (starts a n d).card + bad.card :=
      (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h := Nat.mul_le_mul_left (10*K) b
    rw [Nat.mul_add] at h
    exact h.trans (Nat.add_le_add_left few _)
  have su := Finset.sum_le_sum each
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
    ←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at su
  change 10 * (10*K*H a n) ≤ 10*K*pairs a n + 10*10^n at su
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<10)
  rw [Nat.mul_add,←Nat.mul_assoc 10 K (pairs a n),Nat.mul_left_comm K 10 (H a n),
    ←Nat.mul_assoc 10 K (H a n)]
  exact su

/-- Under a permanent omission the normalized pair count is eventually
strictly larger than its full-range value by a fixed positive margin. -/
theorem excess {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) :
    let Dm := 10^((D m).length+1)
    ∃ N, ∀ n ≥ N, (10*Dm+1)*(H a n)^2 < (Dm*10^n)*pairs a n := by
  intro R
  let W := 10^121+1
  obtain ⟨N,hN⟩ := pair_defect ha (W*R)
  refine ⟨N+(D m).length+3,?_⟩
  intro n hn
  by_contra! low
  have rp : 0 < R := by unfold R;positivity
  have xp : 0 < 10^n := by positivity
  have cost : 10^n*pairs a n ≤ 11*(H a n)^2 := by
    apply Nat.le_of_mul_le_mul_left _ rp
    rw [←Nat.mul_assoc R (10^n),←Nat.mul_assoc R 11]
    exact low.trans (Nat.mul_le_mul_right _ (by omega))
  have den := density_from_pairs ha (by omega : 0 < n) cost
  have deficit : 9*10^n ≤ R*(10^n-H a n) :=
    (missing_term_forces_pos_missing_density ha hm miss (n:=n) (by omega)).2
  rw [Nat.mul_sub] at deficit
  have hbound : H a n ≤ 10^n :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have edge : (10*R+1)*H a n + 10^n ≤ 10*R*10^n := by
    rw [Nat.add_mul,one_mul,Nat.mul_assoc 10,Nat.mul_assoc 10]
    omega
  have debt : R*pairs a n + H a n ≤ R*(10*H a n) := by
    apply Nat.le_of_mul_le_mul_left _ xp
    calc
      10^n*(R*pairs a n + H a n) = (R*10^n)*pairs a n + 10^n*H a n := by ring
      _ ≤ (10*R+1)*(H a n)^2 + 10^n*H a n := Nat.add_le_add_right low _
      _ = ((10*R+1)*H a n + 10^n)*H a n := by ring
      _ ≤ 10*R*10^n*H a n := Nat.mul_le_mul_right _ edge
      _ = 10^n*(R*(10*H a n)) := by ring
  have high := hN n (by omega)
  have more := Nat.mul_le_mul_left W debt
  rw [Nat.mul_add] at more
  rw [Nat.mul_assoc W R, Nat.mul_assoc W R] at high
  have bound : W*H a n ≤ 10^n := by omega
  unfold W at bound
  rw [Nat.add_mul,one_mul] at bound
  omega

theorem test_of_onto {a : ℕ → ℕ} (onto : ∀ m, 0 < m → ∃ i, a i=m) : Test a := by
  intro L N
  let n := N+10*L
  refine ⟨n,by unfold n;omega,?_⟩
  have sub : (Finset.range (10^n)).erase 0 ⊆ termsBelow a n := by
    intro x hx
    obtain ⟨ne,l⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_filter.mpr ⟨l,onto x (Nat.pos_of_ne_zero ne)⟩
  have lower : 10^n-1 ≤ H a n := by
    have h := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by positivity)),Finset.card_range] at h
    exact h
  have up : 10^n ≤ H a n+1 := by omega
  have base : 10*L ≤ H a n := by
    have g : n < 10^n := Nat.lt_pow_self (by decide)
    have b : 10*L ≤ n := Nat.le_add_left _ _
    omega
  have lim : 10*L*10^n ≤ (10*L+1)*H a n := by
    have e := Nat.mul_le_mul_left (10*L) up
    rw [Nat.mul_add,mul_one] at e
    rw [Nat.add_mul,one_mul]
    omega
  calc
    (L*10^n)*pairs a n ≤ (L*10^n)*(10*H a n) := Nat.mul_le_mul_left _ (pairs_bound a n)
    _ = 10*L*10^n*H a n := by ring
    _ ≤ (10*L+1)*H a n*H a n := Nat.mul_le_mul_right _ lim
    _ = (10*L+1)*(H a n)^2 := by ring

theorem pair_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i=m) ↔ Test a := by
  refine ⟨fun h => test_of_onto h.2.2,?_⟩
  intro h
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1,hv.1,?_⟩
  intro m hm
  by_contra! miss
  obtain ⟨N,hN⟩ := excess ha hm miss
  obtain ⟨n,hn,low⟩ := h (10^((D m).length+1)) N
  exact (hN n hn).not_ge low

end Sum301.TenPairs
