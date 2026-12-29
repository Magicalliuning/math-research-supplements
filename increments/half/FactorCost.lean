import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-! Powers of two in the partition weights. Use the factorial recurrence
to isolate the unique maximizing binary digit sum below a power of two. -/
namespace OMA.S_half_connected_spanning_subgraphs.Colors
open Nat

def cost (t : ℕ) := (t.factorial.factorization 2)

theorem cost_even (t : ℕ) : cost (2*t) = cost t + t :=
  Nat.factorization_factorial_mul Nat.prime_two

theorem cost_odd (t : ℕ) : cost (2*t+1) = cost t + t := by
  have h : ¬2 ∣ 2*t+1 := by omega
  unfold cost
  rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h,zero_add,
    Nat.factorization_factorial_mul Nat.prime_two]

lemma cost_dvd (t : ℕ) : 2^(cost t) ∣ t.factorial :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.factorial_ne_zero _)).mpr le_rfl

lemma cost_not (t : ℕ) : ¬2^(cost t+1) ∣ t.factorial := by
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.factorial_ne_zero _)]
  unfold cost
  omega

lemma cost_mono {r t : ℕ} (h : r ≤ t) : cost r ≤ cost t :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.factorial_ne_zero _)).mp
    ((cost_dvd r).trans (Nat.factorial_dvd_factorial h))

lemma cost_height {s t : ℕ} (ht : t < 2^s) :
    t ≤ cost t+s ∧ (t=cost t+s ↔ t+1=2^s) := by
  induction s generalizing t with
  | zero =>
    rw [pow_zero] at ht
    have h : t=0 := by omega
    subst t; simp [cost]
  | succ s ih =>
    rw [pow_succ] at ht ⊢
    let u := t/2
    have hlt : u < 2^s := by unfold u;omega
    have hu := ih hlt
    rcases (show t=2*u ∨ t=2*u+1 by unfold u;omega) with h|h
    · rw [h,cost_even];omega
    · rw [h,cost_odd];omega

theorem cost_peak {k s : ℕ} (hk : k+1=2^s) : k = cost k + s :=
  (cost_height (show k < 2^s by omega)).2.mpr hk

theorem cost_later {k s t : ℕ} (hs : 0 < s) (hk : k+1=2^s) (ht : k<t) :
    cost k+1 ≤ cost t := by
  apply le_trans _ (cost_mono ht)
  have h : 2 ∣ k+1 := by rw [hk];exact dvd_pow_self _ hs.ne'
  unfold cost
  rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
    Finsupp.add_apply]
  have he := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
    (by omega : k+1≠0)).mp (show 2^1 ∣ k+1 by simpa using h)
  omega

theorem first_weight {k s t e : ℕ} (hs : 0 < s) (hk : k+1=2^s) (he : k ≤ t+e)
    (hn : ¬(t=k ∧ e=0)) : cost k+1 ≤ cost t + e := by
  rcases lt_trichotomy t k with h|h|h
  · have hr := cost_height (s:=s) (t:=t) (by omega)
    have := cost_peak hk
    omega
  · subst t;omega
  · have := cost_later hs hk h
    omega

theorem weight_dvd {t e u : ℕ} (h : u ≤ cost t + e) (q : ℕ) :
    2^u ∣ q.descFactorial t * 2^e := by
  apply (Nat.pow_dvd_pow 2 h).trans
  rw [pow_add]
  exact mul_dvd_mul ((cost_dvd t).trans (Nat.factorial_dvd_descFactorial q t)) (dvd_refl _)

#print axioms first_weight
#print axioms weight_dvd
end OMA.S_half_connected_spanning_subgraphs.Colors
