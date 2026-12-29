import Mathlib.Tactic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Arithmetic progressions and deletion of the leading digit
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

All statements here concern arbitrary sets of natural numbers in
an arbitrary base b greater than one. No frequency is assumed.
-/

namespace Sum301

/-- Every finer residue class inside c modulo b^k meets P. -/
def DenseAt (b : ℕ) (P : ℕ → Prop) (k c : ℕ) : Prop :=
  ∀ n ≥ k, ∀ r < b^n, r % (b^k) = c → ∃ x, P x ∧ x % (b^n) = r

def MissShift (b : ℕ) (P : ℕ → Prop) (x : ℕ) : Prop :=
  P x ∧ ∃ d, x < b^(d+1) ∧ ¬ P (x % b^d)

/-- If y is missing but its low n digits occur, the least representative
in P has to be an actual failed one-digit shift. -/
theorem least_rep_fails {b : ℕ} (hb : 1 < b) (P : ℕ → Prop) (n y : ℕ)
    (miss : ¬ P y) (rep : ∃ x, P x ∧ x % b^n = y) :
    ∃ x, MissShift b P x ∧ x % b^n = y := by
  classical
  let x := Nat.find rep
  have spec : P x ∧ x % b^n = y := Nat.find_spec rep
  have big : b^n ≤ x := by
    by_contra! h
    have ex : x = y := (Nat.mod_eq_of_lt h).symm.trans spec.2
    exact miss (ex ▸ spec.1)
  have ex : ∃ d : ℕ, x < b^(d+1) :=
    ⟨x,lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hb)⟩
  let d := Nat.find ex
  have upper : x < b^(d+1) := Nat.find_spec ex
  have hn : n ≤ d := by
    by_contra! h
    exact upper.not_ge ((Nat.pow_le_pow_right (by omega : 0 < b) h).trans big)
  have lower : b^d ≤ x := by
    by_cases h : d = 0
    · rw [h,pow_zero]
      exact (Nat.pow_pos (by omega : 0 < b)).trans_le big
    have he := Nat.find_min ex (show d-1 < Nat.find ex from Nat.sub_lt (by omega) (by decide))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
    exact le_of_not_gt he
  have lt : x % b^d < x := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) lower
  refine ⟨x,⟨spec.1,d,upper,?_⟩,spec.2⟩
  intro h
  exact Nat.find_min rep lt ⟨h,by rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow b hn),spec.2]⟩

theorem refine_class {b : ℕ} {P : ℕ → Prop} {k c n r : ℕ}
    (hd : DenseAt b P k c) (hn : k ≤ n) (hr : r % b^k = c) :
    DenseAt b P n r := by
  intro m hm v hv he
  apply hd m (hn.trans hm) v hv
  rw [←Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow b hn),he,hr]

/-- If the failures miss an entire progression, density there promotes
to membership of every element, including small representatives. -/
theorem progression {b : ℕ} (hb : 1 < b) {P : ℕ → Prop} {k c : ℕ}
    (hd : DenseAt b P k c)
    (none : ¬ ∃ x, MissShift b P x ∧ x % b^k = c) :
    ∀ y, y % b^k = c → P y := by
  intro y hy
  by_contra miss
  let n := k+y
  have hn : k ≤ n := Nat.le_add_right _ _
  have hl : y < b^n := (Nat.lt_pow_self hb).trans_le
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left y k))
  obtain ⟨x,hx,he⟩ := least_rep_fails hb P n y miss (hd n hn y hl hy)
  exact none ⟨x,hx,by rw [←Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow b hn),he,hy]⟩

/-- A missing leading block forces loss density on every residue class
where the original set is dense. The reverse implication is inclusion. -/
theorem same_density {b : ℕ} (hb : 1 < b) {P : ℕ → Prop}
    (avoid : ∃ p, ∀ x, P x → ∀ n : ℕ, x / b^n ≠ p) (k c : ℕ) :
    DenseAt b P k c ↔ DenseAt b (MissShift b P) k c := by
  constructor
  · intro hd n hn r hr he
    by_contra miss
    obtain ⟨p,hp⟩ := avoid
    have cover := progression hb (refine_class hd hn he) miss
    have hmod : (r + b^n*p) % b^n = r := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    apply hp _ (cover _ hmod) n
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hr,Nat.zero_add]
  · intro h n hn r hr he
    obtain ⟨x,hx,hy⟩ := h n hn r hr he
    exact ⟨x,hx.1,hy⟩

end Sum301
