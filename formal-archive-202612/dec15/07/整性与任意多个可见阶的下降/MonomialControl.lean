import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.LinearCombination

namespace MonomialControl
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

def step (K N b : ℕ) := b + N * (b+K) + 1
def budget (K N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | n+1,b => budget K N n (step K N b)

theorem budget_ge (K N n b : ℕ) : b ≤ budget K N n b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [budget]
    exact le_trans (show b ≤ step K N b by unfold step; omega) (ih _)

theorem slope {Q N a : ℕ} {w p u : Γ} (h : Q ≤ N*a)
    (hw : 0 ≤ w) (hp : a • w ≤ p+u) :
    Q • w ≤ N • (p+u) := by
  calc Q • w ≤ (N*a) • w := nsmul_le_nsmul_left hw h
       _ = N • (a • w) := by rw [mul_smul]
       _ ≤ _ := nsmul_le_nsmul_right hp N

theorem descend {Q K N b : ℕ} {p p' w u : Γ}
    (hp : p ≤ b • u) (hw : Q • w ≤ N • (p + K • u))
    (hl : p' ≤ p + Q • w + u) : p' ≤ step K N b • u := by
  have hw' := hw.trans (nsmul_le_nsmul_right (add_le_add_left hp (K • u)) N)
  unfold step
  rw [add_smul,add_smul,mul_smul,add_smul,one_smul]
  exact hl.trans (add_le_add_left (add_le_add hp hw') u)

theorem lowerChain {Q K N : ℕ} {u : Γ} (hu : 0 ≤ u)
    (P W : ℕ → Γ)
    (hstep : ∀ i, i ≤ K → 0 < i → Q • W i ≤ N • (P i + K • u) ∧
      ∃ j, j < i ∧ P j ≤ P i + Q • W i + u)
    (n i b : ℕ) (hn : n ≤ K) (hi : i ≤ n) (hp : P i ≤ b • u) :
    P 0 ≤ budget K N n b • u := by
  induction n generalizing i b with
  | zero =>
    have hi0 : i = 0 := by omega
    simpa [hi0,budget] using hp
  | succ n ih =>
    by_cases hi0 : i = 0
    · subst i
      exact hp.trans (nsmul_le_nsmul_left hu (budget_ge K N _ _))
    obtain ⟨hw,j,hj,hl⟩ := hstep i (hi.trans hn) (Nat.pos_of_ne_zero hi0)
    rw [budget]
    exact ih j _ (by omega) (by omega) (descend hp hw hl)

theorem ceiling {Q K N n : ℕ} {u w : Γ} (hu : 0 ≤ u)
    (P W : ℕ → Γ)
    (hstep : ∀ i, i ≤ K → 0 < i → Q • W i ≤ N • (P i + K • u) ∧
      ∃ j, j < i ∧ P j ≤ P i + Q • W i + u)
    (hn : n ≤ K) (hs : ∃ i, i ≤ n ∧ P i ≤ u)
    (hf : Q • w ≤ N • (P 0 + K • u)) :
    Q • w ≤ (N * (budget K N n 1 + K)) • u := by
  obtain ⟨i,hi,hp⟩ := hs
  have h := lowerChain hu P W hstep n i 1 hn hi (by simpa)
  rw [mul_smul,add_smul]
  exact hf.trans (nsmul_le_nsmul_right (add_le_add_left h (K • u)) N)

theorem integralTest {C : ℕ} {x y t : Γ}
    (h : -x ≤ C • y) (ht : y ≤ t) : 0 ≤ x + C • t := by
  exact neg_le_iff_add_nonneg'.mp (h.trans (nsmul_le_nsmul_right ht C))

theorem rowIdentity {F : Type*} [Field F] (A R L c : F)
    (h : c = -A * R) (h' : R+c+L = 0) :
    (1-A)*c = A*L := by
  linear_combination h - A*h'

theorem integralOfValuations {F : Type*} [Field F] (s : Set F) (x : F)
    (h : ∀ V : ValuationSubring F, s ⊆ V.toSubring → x ∈ V) :
    IsIntegral (Subring.closure s) x := by
  change x ∈ (integralClosure (Subring.closure s) F).toSubring
  rw [← iInf_valuationSubring_superset,Subring.mem_iInf]
  exact fun V => h V.1 V.2

theorem chooseStrict {e d n : ℕ} (he : 0 < e) (hed : e ≤ d) (hd : d < n) :
    d.choose e < n.choose e := by
  cases e with
  | zero => omega
  | succ i =>
    apply lt_of_lt_of_le _ (Nat.choose_le_choose (i+1) hd)
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

theorem twoVisible {e d n p : ℕ} (he : 0 < e) (hed : e ≤ d) (hd : d < n)
    (h : p ∣ n.choose e - d.choose e) : p ≤ n.choose e := by
  have ht := chooseStrict he hed hd
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt ht) h).trans (Nat.sub_le _ _)

theorem switchPrime {e n : ℕ} (he : 0 < e) (hen : e < n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n.choose e ∧ p ≤ n.choose e := by
  have ht := chooseStrict he (le_refl _) hen
  rw [Nat.choose_self] at ht
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd ht.ne'
  exact ⟨p,hp,h,Nat.le_of_dvd (Nat.choose_pos hen.le) h⟩

theorem unboundedInput {m p : ℕ} (hm : 0 < m)
    (hp : (2*m+1).choose (m+1) < p) :
    ¬ p ∣ (2*m+1).choose (m+1) ∧
      (2*m+1).choose (m+1) % p ≠ 1 ∧
      2*((2*m+1)-(m+1)) = 2*m+1-1 ∧ 2*((m+1)-1) = 2*m+1-1 := by
  have h : m+1 < 2*m+1 := by omega
  have ht := chooseStrict (Nat.succ_pos m) (le_refl _) h
  rw [Nat.choose_self] at ht
  exact ⟨fun hd => hp.not_ge (Nat.le_of_dvd (Nat.choose_pos h.le) hd),
     by rw [Nat.mod_eq_of_lt hp]; exact ht.ne',by omega,by omega⟩

end MonomialControl
#print axioms MonomialControl.budget_ge
#print axioms MonomialControl.slope
#print axioms MonomialControl.descend
#print axioms MonomialControl.lowerChain
#print axioms MonomialControl.ceiling
#print axioms MonomialControl.integralTest
#print axioms MonomialControl.rowIdentity
#print axioms MonomialControl.integralOfValuations
#print axioms MonomialControl.chooseStrict
#print axioms MonomialControl.twoVisible
#print axioms MonomialControl.switchPrime
#print axioms MonomialControl.unboundedInput
