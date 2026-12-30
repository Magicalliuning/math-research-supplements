import BoundaryCost
import TenGrowth

/-!
# A finite budget for scales with few short pairs

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
A permanent omission forces an explicit bound on the total weight
of the exceptional scales. For the actual sequence the sparse estimate
also bounds their number. The weighted estimate works for finite inventories.
-/

namespace Sum301.TenPairs
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy
open Sum301.StuckTransfer Sum301.PrefixDensityClosure
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open scoped Classical
noncomputable section

def loss (a : ℕ → ℕ) (n : ℕ) := 10*H a n - pairs a n
def light (a : ℕ → ℕ) (k n : ℕ) : Prop :=
  k+2 ≤ n ∧ (10^k*10^n)*pairs a n ≤ (10*10^k+1)*(H a n)^2
def weight (a : ℕ → ℕ) (n : ℕ) : ℚ := (H a n : ℚ)/10^n

theorem telescoping {a : ℕ → ℕ} (cut : Guarded a 12) (N : ℕ) :
    (∑ n ∈ Finset.range N, (loss a n : ℚ)/10^n) +
    10*(budget a N : ℚ)/10^N ≤ 10*(budget a 0 : ℚ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : budget a (N+1)+loss a N ≤ 10*budget a N := by
      have e := budget_step cut N
      have l := pairs_bound a N
      unfold loss
      omega
    have q : (budget a (N+1) : ℚ)+(loss a N : ℚ) ≤ 10*(budget a N : ℚ) := by
      exact_mod_cast h
    rw [Finset.sum_range_succ,add_assoc]
    refine le_trans (add_le_add le_rfl ?_) ih
    rw [pow_succ]
    field_simp
    linarith

theorem summable_loss {a : ℕ → ℕ} (cut : Guarded a 12) (W : Finset ℕ) :
    (∑ n ∈ W, (loss a n : ℚ)/10^n) ≤ 1920 := by
  let N := W.sup id+1
  have sb : W ⊆ Finset.range N := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))
  have b : (budget a 0 : ℚ) ≤ 192 := by exact_mod_cast budget_zero a
  calc
    _ ≤ ∑ n ∈ Finset.range N, (loss a n : ℚ)/10^n :=
      Finset.sum_le_sum_of_subset_of_nonneg sb (fun _ _ _ => by positivity)
    _ ≤ 10*(budget a 0 : ℚ) := (le_add_of_nonneg_right (by positivity)).trans (telescoping cut N)
    _ ≤ 1920 := by linarith

/-- One missing positive value forbids the prefix 10m+9 and hence
loses a complete quotient slot, except for the finite seed. -/
theorem density_cap {a : ℕ → ℕ} (cut : Guarded a 12)
    {m k : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) (hk : 10*m+9 < 10^k)
    {n : ℕ} (hn : k+2 ≤ n) :
    (10*10^k+1)*H a n + 10^n ≤ 10*10^k*10^n := by
  let P := postSeedPref a
  have hole : ¬P (10*m+9) := by
    intro p
    obtain ⟨i,e⟩ := force cut hm (by decide : (9:ℕ) ≠ 0) (by decide) p
    exact miss i e
  have sub : prefSet P k ⊆ (Finset.range (10^k)).erase (10*m+9) := by
    intro x hx
    obtain ⟨l,p⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun eq => hole (eq ▸ p),l⟩
  have first : A a k + 1 ≤ 10^k := by
    have h := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk),Finset.card_range] at h
    change A a k ≤ 10^k-1 at h
    omega
  have all (j : ℕ) : A a (k+j)+10^j ≤ 10^(k+j) := by
    induction j with
    | zero => simpa using first
    | succ i ih =>
      have h := A_succ_add_R_le P (pref_closed a) (k+i)
      change A a (k+i+1)+_ ≤ 10*A a (k+i) at h
      rw [←Nat.add_assoc k i 1,pow_succ' 10 i,pow_succ' 10 (k+i)]
      omega
  let t := n-k
  have eq : k+t=n := by unfold t;omega
  have v := all t
  rw [eq] at v
  have big : 100 ≤ 10^t := Nat.pow_le_pow_right (by decide : 0 < 10) (by unfold t;omega : 2≤t)
  have e := termsBelow_le_prefSet_add_seed a n
  change H a n ≤ A a n+12 at e
  have l : 2*H a n + 10^t ≤ 2*10^n := by omega
  have u := Nat.mul_le_mul_left (10^k) l
  rw [Nat.mul_add,Nat.mul_left_comm (10^k) 2,←pow_add 10 k t,eq,Nat.mul_left_comm (10^k) 2] at u
  rw [Nat.add_mul,one_mul,Nat.mul_assoc 10,Nat.mul_assoc 10]
  omega

theorem pay {a : ℕ → ℕ} (cut : Guarded a 12)
    {m k : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) (hk : 10*m+9 < 10^k)
    {n : ℕ} (good : light a k n) : H a n ≤ 10^k * loss a n := by
  have cap := density_cap cut hm miss hk good.1
  have debt : 10^k*pairs a n + H a n ≤ 10^k*(10*H a n) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 10^n)
    calc
      10^n*(10^k*pairs a n+H a n) = 10^k*10^n*pairs a n+10^n*H a n := by ring
      _ ≤ (10*10^k+1)*(H a n)^2+10^n*H a n := Nat.add_le_add_right good.2 _
      _ = ((10*10^k+1)*H a n+10^n)*H a n := by ring
      _ ≤ 10*10^k*10^n*H a n := Nat.mul_le_mul_right _ cap
      _ = 10^n*(10^k*(10*H a n)) := by ring
  unfold loss
  rw [Nat.mul_sub]
  omega

theorem light_weight {a : ℕ → ℕ} (cut : Guarded a 12)
    {m k : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) (hk : 10*m+9 < 10^k)
    {W : Finset ℕ} (good : ∀ n ∈ W, light a k n) :
    (∑ n ∈ W, weight a n) ≤ (10:ℚ)^k*1920 := by
  calc
    _ ≤ ∑ n ∈ W, (10:ℚ)^k*((loss a n : ℚ)/10^n) := by
      refine Finset.sum_le_sum (fun n hn => ?_)
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast pay cut hm miss hk (good n hn)) (by positivity)
    _ ≤ (10:ℚ)^k*1920 := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (summable_loss cut W) (by positivity)

/-- An absolute upper bound on the number of exceptional scales, uniform
in the final cutoff. This part uses the sparse-range argument. -/
theorem light_number {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m k : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) (hk : 10*m+9 < 10^k)
    {W : Finset ℕ} (good : ∀ n ∈ W, light a k n) :
    W.card ≤ 10^121 * (10^k * 1920) := by
  have point (n : ℕ) (hn : n ∈ W) : (1:ℚ) ≤ 10^121*weight a n := by
    obtain ⟨lo,h⟩ := good n hn
    have cost : 10^n*pairs a n ≤ 11*(H a n)^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<10^k)
      rw [←Nat.mul_assoc (10^k) (10^n),←Nat.mul_assoc (10^k) 11]
      have pos : 0 < 10^k := by positivity
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    have density := density_from_pairs ha (by omega : 0 < n) cost
    unfold weight
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast density
  have h := Finset.sum_le_sum point
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,←Finset.mul_sum] at h
  have b := h.trans (mul_le_mul_of_nonneg_left
    (light_weight (actual_guards ha) hm miss hk good) (by positivity))
  exact_mod_cast b

end
end Sum301.TenPairs
