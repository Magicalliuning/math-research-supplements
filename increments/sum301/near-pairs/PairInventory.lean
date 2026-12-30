import LimitedWindows

/-!
# One finite inventory of near pairs certifies pointwise coverage

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
All statistics in a certificate use the first M terms. The extension
by repeating the last term preserves the guarded property. It is not
claimed to satisfy the infinite adjacent-sum equation.
-/

namespace Sum301.TenPairs
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy
open scoped Classical
noncomputable section

def inventory (a : ℕ → ℕ) (M i : ℕ) := a (min i (M-1))

theorem inventory_range {a : ℕ → ℕ} {M x : ℕ} (hm : 0<M) :
    (∃ i, inventory a M i=x) ↔ ∃ i<M, a i=x := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨min i (M-1),by omega,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,by unfold inventory; rw [min_eq_left (by omega : i≤M-1),h]⟩

theorem inventory_guard {a : ℕ → ℕ} (cut : Guarded a 12) {M : ℕ} (hm : 13 ≤ M) :
    Guarded (inventory a M) 12 := by
  intro i hi m d w hp nz eq
  obtain ⟨j,hj,v⟩ := cut (min i (M-1)) (by omega) m d w hp nz eq
  exact ⟨j,by omega,by unfold inventory;rw [min_eq_left (by omega : j≤M-1),v]⟩

def Certificate (a : ℕ → ℕ) (M k : ℕ) (W : Finset ℕ) : Prop :=
  13 ≤ M ∧ (∀ n ∈ W, light (inventory a M) k n) ∧
    (10:ℚ)^k*1920 < ∑ n ∈ W, weight (inventory a M) n

/-- The conclusion concerns the same observed inventory. An arbitrary
positive target with 10m+9 < 10^k is already present. -/
theorem certified {a : ℕ → ℕ} (cut : Guarded a 12) {M k : ℕ} {W : Finset ℕ}
    (cert : Certificate a M k W) {m : ℕ} (hp : 0 < m) (hk : 10*m+9 < 10^k) :
    ∃ i<M, a i=m := by
  obtain ⟨hm,g,b⟩ := cert
  apply (inventory_range (by omega : 0<M)).mp
  by_contra! miss
  exact b.not_ge (light_weight (inventory_guard cut hm) hp miss hk g)

theorem finite_hits {a : ℕ → ℕ} (onto : ∀ m, 0 < m → ∃ i, a i=m)
    (T : ℕ) : ∃ M ≥ 13, ∀ x<T, 0<x → ∃ i<M, a i=x := by
  induction T with
  | zero => exact ⟨13,le_rfl,fun x h => (Nat.not_lt_zero x h).elim⟩
  | succ T ih =>
    obtain ⟨M,hm,p⟩ := ih
    by_cases z : T=0
    · exact ⟨M,hm,fun x l pos => by omega⟩
    obtain ⟨i,hi⟩ := onto T (by omega)
    refine ⟨M+i+1,by omega,?_⟩
    intro x lt pos
    by_cases e : x=T
    · exact ⟨i,by omega,hi.trans e.symm⟩
    obtain ⟨j,l,t⟩ := p x (by omega) pos
    exact ⟨j,by omega,t⟩

theorem filled {a : ℕ → ℕ} {k n : ℕ} (kn : k+2≤n)
    (full : 10^n-1 ≤ H a n) : light a k n ∧ (1:ℚ) ≤ 2*weight a n := by
  have power : 10^k*100 ≤ 10^n := by
    have h := Nat.pow_le_pow_right (by decide : 0<10) kn
    rw [pow_add] at h
    exact h
  have p : 0<10^k := by positivity
  have base : 10*10^k ≤ H a n := by omega
  constructor
  · refine ⟨kn,?_⟩
    have up : 10^n ≤ H a n+1 := by omega
    have lim : 10*10^k*10^n ≤ (10*10^k+1)*H a n := by
      have e := Nat.mul_le_mul_left (10*10^k) up
      rw [Nat.mul_add,mul_one] at e
      rw [Nat.add_mul,one_mul]
      omega
    calc
      _ ≤ (10^k*10^n)*(10*H a n) := Nat.mul_le_mul_left _ (pairs_bound a n)
      _ = 10*10^k*10^n*H a n := by ring
      _ ≤ (10*10^k+1)*H a n*H a n := Nat.mul_le_mul_right _ lim
      _ = (10*10^k+1)*(H a n)^2 := by ring
  · have h : 10^n ≤ 2*H a n := by omega
    unfold weight
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast h

theorem certificates {a : ℕ → ℕ} (onto : ∀ m, 0 < m → ∃ i, a i=m)
    (k : ℕ) : ∃ M W, Certificate a M k W := by
  let l := 10^k*3840+1
  let W := Finset.Ico (k+2) (k+2+l)
  obtain ⟨M,hm,cov⟩ := finite_hits onto (10^(k+2+l))
  let b := inventory a M
  have good (n : ℕ) (hn : n ∈ W) : light b k n ∧ (1:ℚ) ≤ 2*weight b n := by
    obtain ⟨kn,lt⟩ := Finset.mem_Ico.mp hn
    apply filled kn
    have sub : (Finset.range (10^n)).erase 0 ⊆ termsBelow b n := by
      intro x hx
      obtain ⟨nz,lo⟩ := Finset.mem_erase.mp hx
      have r := cov x ((Finset.mem_range.mp lo).trans_le
        (Nat.pow_le_pow_right (by decide) lt.le)) (Nat.pos_of_ne_zero nz)
      exact Finset.mem_filter.mpr ⟨lo,(inventory_range (by omega : 0<M)).mpr r⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by positivity)),Finset.card_range] at h
    exact h
  refine ⟨M,W,hm,fun n hn => (good n hn).1,?_⟩
  have s := Finset.sum_le_sum (fun n (hn : n ∈ W) => (good n hn).2)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,←Finset.mul_sum] at s
  have size : W.card=10^k*3840+1 := by unfold W l;rw [Nat.card_Ico];omega
  have t : (10:ℚ)^k*3840+1 = (W.card : ℚ) := by exact_mod_cast size.symm
  change (10:ℚ)^k*1920 < ∑ n ∈ W, weight b n
  linarith only [t,s]

theorem finite_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i=m) ↔
      ∀ k : ℕ, ∃ M W, Certificate a M k W := by
  refine ⟨fun p => certificates p.2.2,?_⟩
  intro h
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1,hv.1,?_⟩
  intro m hm
  obtain ⟨M,W,g⟩ := h (10*m+9)
  obtain ⟨i,_,hi⟩ := certified (actual_guards ha) g hm (Nat.lt_pow_self (by decide))
  exact ⟨i,hi⟩

end
end Sum301.TenPairs
