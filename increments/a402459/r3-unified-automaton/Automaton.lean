import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import EveryCarry

/-!
# Unified carry-automaton and cubic lower bound for OEIS A402459 R3

Liuning Peng (@Magicalliuning), 29 December 2026.

Unifies the carry automata across all three branches of `R3`:
- `R3.H2` (`c = 0`) and `R3.H3` (`c > 0`), where `a + c + 1 = 2 * u` and `a ∈ {0, 1}*`:
  - `wt_automaton_general`: `wt k a ≤ 2 * wt2 k u + ds k m` (for `2 * u = a + m`)
  - `wt2_two_le_ds_add_one`: `2 * wt2 k u ≤ ds k a + ds k m + 1` (no `{0,1}` assumption!)
  - `wt2_two_le_wt_add_ds`: `2 * wt2 k u ≤ wt k a + ds k m + 1`
  - `ds_two_u_bound`: `ds k (2 * u) ≤ 2 * wt2 k u + 2 * ds k m`
  - `r3_h23_cubic` & `r3_even_cubic`: combines `wt_automaton_general` with
    `PrefixSquare.all_carries` (from `cubic-prefix/EveryCarry.lean`, reused verbatim)
    to prove `wt2(u) + ds(c + 1) = Ω(n^(1/3))` uniformly across `R3.H2` and `R3.H3`.
- `R3.H1`, where `2 * u + c = a` and `a ∈ {0, 1}*`:
  - `wt_automaton_add`: `wt k a ≤ 2 * wt2 k u + ds k c` (sharp: `u = (3^k-1)/2, c = 1, a = 3^k` attains equality at `k + 1`)
  - `wt_automaton_add_wt`: `wt k a ≤ 2 * wt2 k u + 2 * wt k c`

Note: for `2 * u + c = a`, `ds k (2 * u) ≤ 2 * wt2 k u + 2 * ds k c` is false in general
(counterexample: `u = 4, c = 1, a = 9, k = 2` gives `4 > 2`), so only the `wt k a` bound holds.

Pure Mathlib, Lean 4.33.1, zero ABC.
Reuses `TernarySum.lean`, `PairedSum.lean`, `PrefixBound.lean`, `EveryCarry.lean`
verbatim from `cubic-prefix/`.
-/

namespace R3Automaton

open PrefixSquare

/-- Number of nonzero ternary digits below position `n`. -/
def wt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 3 = 0 then 0 else 1) + wt n (x / 3)

/-- Number of ternary digits equal to `2` below position `n`. -/
def wt2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 3 = 2 then 1 else 0) + wt2 n (x / 3)

theorem wt2_mono {k n : ℕ} (h : k ≤ n) (x : ℕ) : wt2 k x ≤ wt2 n x := by
  induction k generalizing n x with
  | zero => simp [wt2]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [wt2, wt2]
      exact Nat.add_le_add_left (ih (by omega) (x / 3)) _

/-- For any `a` with ternary digits below `k` in `{0, 1}`, digit sum equals weight. -/
theorem ds_eq_wt_binary {k a : ℕ} (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    ds k a = wt k a := by
  induction k generalizing a with
  | zero => simp [ds, wt]
  | succ k ih =>
    have h0 : a % 3 ≤ 1 := by simpa using ha 0 (by omega)
    have h' : ∀ i < k, (a / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact ha (i + 1) (by omega)
    rw [ds, wt, ih h']; split <;> omega

/-- Digit sum is at most twice the nonzero weight. -/
theorem ds_le_two_wt (k x : ℕ) : ds k x ≤ 2 * wt k x := by
  induction k generalizing x with
  | zero => simp [ds, wt]
  | succ k ih =>
    rw [ds, wt]
    have := ih (x / 3)
    split <;> omega

private theorem digit_step (u a m : ℕ) (t : ℤ)
    (heq : ((2 * u : ℕ) : ℤ) + t = (a : ℤ) + (m : ℤ)) :
    let t' : ℤ := (2 * ((u % 3 : ℕ) : ℤ) + t - ((a % 3 : ℕ) : ℤ) - ((m % 3 : ℕ) : ℤ)) / 3
    2 * ((u % 3 : ℕ) : ℤ) + t - ((a % 3 : ℕ) : ℤ) - ((m % 3 : ℕ) : ℤ) = 3 * t' ∧
    ((2 * (u / 3) : ℕ) : ℤ) + t' = ((a / 3 : ℕ) : ℤ) + ((m / 3 : ℕ) : ℤ) := by
  have hu := Nat.mod_add_div u 3
  have ha := Nat.mod_add_div a 3
  have hm := Nat.mod_add_div m 3
  have h1 : (u : ℤ) = (u % 3 : ℕ) + 3 * (u / 3 : ℕ) := by exact_mod_cast hu.symm
  have h2 : (a : ℤ) = (a % 3 : ℕ) + 3 * (a / 3 : ℕ) := by exact_mod_cast ha.symm
  have h3 : (m : ℤ) = (m % 3 : ℕ) + 3 * (m / 3 : ℕ) := by exact_mod_cast hm.symm
  dsimp only
  constructor
  · omega
  · push_cast at heq ⊢
    omega

/-- Potential-function carry automaton for `2 * u + t = a + m` with `t ∈ {-1, 0, 1}`,
digits of `a` below `k` in `{0, 1}`, and potential `Φ(t) = |t|`. -/
private theorem automaton_pot (k : ℕ) :
    ∀ u a m : ℕ, ∀ t : ℤ, -1 ≤ t → t ≤ 1 →
      ((2 * u : ℕ) : ℤ) + t = (a : ℤ) + (m : ℤ) →
      (∀ i < k, a / 3 ^ i % 3 ≤ 1) →
      (wt k a : ℤ) ≤ 2 * (wt2 k u : ℤ) + (ds k m : ℤ) + |t| := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _; simp [wt, wt2, ds]
  | succ k ih =>
    intro u a m t htlo hthi heq ha
    have ha0 : a % 3 ≤ 1 := by simpa using ha 0 (by omega)
    have ha' : ∀ i < k, (a / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact ha (i + 1) (by omega)
    obtain ⟨hdiv_exact, heq'⟩ := digit_step u a m t heq
    set t' : ℤ := (2 * ((u % 3 : ℕ) : ℤ) + t - ((a % 3 : ℕ) : ℤ) - ((m % 3 : ℕ) : ℤ)) / 3
    have hu0 : u % 3 < 3 := Nat.mod_lt u (by decide)
    have hm0 : m % 3 < 3 := Nat.mod_lt m (by decide)
    have hlo' : -1 ≤ t' := by omega
    have hhi' : t' ≤ 1 := by omega
    have hstep := ih (u / 3) (a / 3) (m / 3) t' hlo' hhi' heq' ha'
    have hlocal : ((if a % 3 = 0 then 0 else 1 : ℕ) : ℤ) + |t'| ≤
        2 * ((if u % 3 = 2 then 1 else 0 : ℕ) : ℤ) + ((m % 3 : ℕ) : ℤ) + |t| := by
      have ht_c : t = -1 ∨ t = 0 ∨ t = 1 := by omega
      have ht'_c : t' = -1 ∨ t' = 0 ∨ t' = 1 := by omega
      rcases ht_c with rfl | rfl | rfl <;> rcases ht'_c with ht'v | ht'v | ht'v <;>
        simp [ht'v] <;> split_ifs <;> omega
    rw [wt, wt2, ds]
    push_cast at hlocal ⊢
    linarith only [hstep, hlocal]

/-- Reverse potential-function automaton for `2 * u + t = a + m` with `t ∈ {-1, 0, 1}`,
requiring no binary restriction on `a`. -/
private theorem rev_automaton_pot (k : ℕ) :
    ∀ u a m : ℕ, ∀ t : ℤ, -1 ≤ t → t ≤ 1 →
      ((2 * u : ℕ) : ℤ) + t = (a : ℤ) + (m : ℤ) →
      2 * (wt2 k u : ℤ) + t ≤ (ds k a : ℤ) + (ds k m : ℤ) + 1 := by
  induction k with
  | zero => intro _ _ _ _ _ _ _; simp [wt2, ds]; omega
  | succ k ih =>
    intro u a m t htlo hthi heq
    obtain ⟨hdiv_exact, heq'⟩ := digit_step u a m t heq
    set t' : ℤ := (2 * ((u % 3 : ℕ) : ℤ) + t - ((a % 3 : ℕ) : ℤ) - ((m % 3 : ℕ) : ℤ)) / 3
    have hu0 : u % 3 < 3 := Nat.mod_lt u (by decide)
    have ha0 : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hm0 : m % 3 < 3 := Nat.mod_lt m (by decide)
    have hlo' : -1 ≤ t' := by omega
    have hhi' : t' ≤ 1 := by omega
    have hstep := ih (u / 3) (a / 3) (m / 3) t' hlo' hhi' heq'
    have hlocal : 2 * ((if u % 3 = 2 then 1 else 0 : ℕ) : ℤ) + t ≤
        ((a % 3 : ℕ) : ℤ) + ((m % 3 : ℕ) : ℤ) + t' := by
      split_ifs <;> omega
    rw [wt2, ds, ds]
    push_cast at hlocal ⊢
    linarith only [hstep, hlocal]

/-- Carry-automaton upper bound for `2 * u = a + m` with digits of `a` below `k` in `{0, 1}`:
covers `R3.H2` (`m = 1`) and `R3.H3` (`m = c + 1`). -/
theorem wt_automaton_general {k u a m : ℕ} (heq : 2 * u = a + m)
    (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    wt k a ≤ 2 * wt2 k u + ds k m := by
  have h := automaton_pot k u a m 0 (by decide) (by decide)
    (by exact_mod_cast (by omega : 2 * u + 0 = a + m)) ha
  have : (wt k a : ℤ) ≤ 2 * (wt2 k u : ℤ) + (ds k m : ℤ) := by simpa using h
  exact_mod_cast this

/-- Reverse automaton bound for any `2 * u = a + m` (no `{0, 1}` assumption on `a`). -/
theorem wt2_two_le_ds_add_one {k u a m : ℕ} (heq : 2 * u = a + m) :
    2 * wt2 k u ≤ ds k a + ds k m + 1 := by
  have h := rev_automaton_pot k u a m 0 (by decide) (by decide)
    (by exact_mod_cast (by omega : 2 * u + 0 = a + m))
  have : 2 * (wt2 k u : ℤ) ≤ (ds k a : ℤ) + (ds k m : ℤ) + 1 := by simpa using h
  exact_mod_cast this

/-- Reverse automaton bound specialized to `a` with digits below `k` in `{0, 1}`. -/
theorem wt2_two_le_wt_add_ds {k u a m : ℕ} (heq : 2 * u = a + m)
    (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    2 * wt2 k u ≤ wt k a + ds k m + 1 := by
  simpa [ds_eq_wt_binary ha] using wt2_two_le_ds_add_one (k := k) heq

/-- Two-sided equivalence between `wt k a` and `2 * wt2 k u` for `2 * u = a + m`, `a ∈ {0, 1}*`. -/
theorem wt_wt2_equiv {k u a m : ℕ} (heq : 2 * u = a + m)
    (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    wt k a ≤ 2 * wt2 k u + ds k m ∧ 2 * wt2 k u ≤ wt k a + ds k m + 1 :=
  ⟨wt_automaton_general heq ha, wt2_two_le_wt_add_ds heq ha⟩

/-- Corollary: `wt k a ≤ 2 * wt2 k u + 2 * wt k m`. -/
theorem wt_automaton_wt {k u a m : ℕ} (heq : 2 * u = a + m)
    (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    wt k a ≤ 2 * wt2 k u + 2 * wt k m :=
  (wt_automaton_general heq ha).trans (Nat.add_le_add_left (ds_le_two_wt k m) _)

/-- Corollary: `ds k (2 * u) ≤ 2 * wt2 k u + 2 * ds k m` for `2 * u = a + m`, `a ∈ {0, 1}*`. -/
theorem ds_two_u_bound {k u a m : ℕ} (heq : 2 * u = a + m)
    (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    ds k (2 * u) ≤ 2 * wt2 k u + 2 * ds k m := by
  rw [heq]
  have h1 := PrefixSquare.add k a m
  rw [ds_eq_wt_binary ha] at h1
  have h2 := wt_automaton_general heq ha
  omega

/-- Potential-function carry automaton for `R3.H1` (`2 * u + c + t = a`, `t ∈ {0, 1, 2}`,
digits of `a` below `k` in `{0, 1}`, linear potential `Φ(t) = t`). -/
private theorem automaton_add_pot (k : ℕ) :
    ∀ u a c : ℕ, ∀ t : ℤ, 0 ≤ t → t ≤ 2 →
      ((2 * u + c : ℕ) : ℤ) + t = (a : ℤ) →
      (∀ i < k, a / 3 ^ i % 3 ≤ 1) →
      (wt k a : ℤ) ≤ 2 * (wt2 k u : ℤ) + (ds k c : ℤ) + t := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _; simp [wt, wt2, ds]; omega
  | succ k ih =>
    intro u a c t htlo hthi heq ha
    have ha0 : a % 3 ≤ 1 := by simpa using ha 0 (by omega)
    have ha' : ∀ i < k, (a / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact ha (i + 1) (by omega)
    have hu := Nat.mod_add_div u 3
    have hc := Nat.mod_add_div c 3
    have ha_div := Nat.mod_add_div a 3
    have h1 : (u : ℤ) = (u % 3 : ℕ) + 3 * (u / 3 : ℕ) := by exact_mod_cast hu.symm
    have h2 : (c : ℤ) = (c % 3 : ℕ) + 3 * (c / 3 : ℕ) := by exact_mod_cast hc.symm
    have h3 : (a : ℤ) = (a % 3 : ℕ) + 3 * (a / 3 : ℕ) := by exact_mod_cast ha_div.symm
    set t' : ℤ := (2 * ((u % 3 : ℕ) : ℤ) + ((c % 3 : ℕ) : ℤ) + t - ((a % 3 : ℕ) : ℤ)) / 3
    have hdiv_exact : 2 * ((u % 3 : ℕ) : ℤ) + ((c % 3 : ℕ) : ℤ) + t - ((a % 3 : ℕ) : ℤ) = 3 * t' := by
      omega
    have heq' : ((2 * (u / 3) + c / 3 : ℕ) : ℤ) + t' = ((a / 3 : ℕ) : ℤ) := by
      push_cast at heq ⊢; omega
    have hu0 : u % 3 < 3 := Nat.mod_lt u (by decide)
    have hc0 : c % 3 < 3 := Nat.mod_lt c (by decide)
    have hlo' : 0 ≤ t' := by omega
    have hhi' : t' ≤ 2 := by omega
    have hstep := ih (u / 3) (a / 3) (c / 3) t' hlo' hhi' heq' ha'
    have hlocal : ((if a % 3 = 0 then 0 else 1 : ℕ) : ℤ) + t' ≤
        2 * ((if u % 3 = 2 then 1 else 0 : ℕ) : ℤ) + ((c % 3 : ℕ) : ℤ) + t := by
      split_ifs <;> omega
    rw [wt, wt2, ds]
    push_cast at hlocal ⊢
    linarith only [hstep, hlocal]

/-- Carry-automaton bound for `R3.H1` (`2 * u + c = a`, digits of `a` below `k` in `{0, 1}`). -/
theorem wt_automaton_add {k u a c : ℕ} (heq : 2 * u + c = a)
    (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    wt k a ≤ 2 * wt2 k u + ds k c := by
  have h := automaton_add_pot k u a c 0 (by decide) (by decide)
    (by exact_mod_cast (by omega : 2 * u + c + 0 = a)) ha
  have : (wt k a : ℤ) ≤ 2 * (wt2 k u : ℤ) + (ds k c : ℤ) := by simpa using h
  exact_mod_cast this

/-- Corollary for `R3.H1`: `wt k a ≤ 2 * wt2 k u + 2 * wt k c`. -/
theorem wt_automaton_add_wt {k u a c : ℕ} (heq : 2 * u + c = a)
    (ha : ∀ i < k, a / 3 ^ i % 3 ≤ 1) :
    wt k a ≤ 2 * wt2 k u + 2 * wt k c :=
  (wt_automaton_add heq ha).trans (Nat.add_le_add_left (ds_le_two_wt k c) _)

/-- Unified cubic lower bound for `2 * u = a + m`, `a ∈ {0, 1}*`, and `u^2` zero-free below `2 * k`.
Covers both `R3.H2` (`m = 1`, `ds k 1 = 1`) and `R3.H3` (`m = c + 1`). -/
theorem r3_h23_cubic {k u a m : ℕ}
    (heq : 2 * u = a + m)
    (ha : ∀ i < 2 * k, a / 3 ^ i % 3 ≤ 1)
    (hsq : Dense (2 * k) (u ^ 2)) :
    Bound k (2 * wt2 k u + 2 * ds k m) (2 * wt2 (2 * k) u + 2 * ds (2 * k) m) := by
  have hcub := cubic hsq
  have ha_k : ∀ i < k, a / 3 ^ i % 3 ≤ 1 := fun i hi => ha i (by omega)
  have h1 := ds_two_u_bound (k := k) heq ha_k
  have h2 := ds_two_u_bound (k := 2 * k) heq ha
  exact Bound.mono hcub h1 h2

/-- Direct corollary on `R3.H2` (`c = 0`) and `R3.H3` (`c > 0`) combined,
reusing `PrefixSquare.all_carries` from `cubic-prefix/EveryCarry.lean`:
`a + c + 1 = 2 * u`, `u^2 + b + 1 = 3^n * (c + 1)`, `a, b ∈ {0, 1}*`. -/
theorem r3_even_cubic {n u a b c k : ℕ}
    (hk : 2 * k ≤ n)
    (ha_eq : a + c + 1 = 2 * u) (hb_eq : u ^ 2 + b + 1 = 3 ^ n * (c + 1))
    (ha : ∀ i < 2 * k, a / 3 ^ i % 3 ≤ 1) (hb : ∀ i < n, b / 3 ^ i % 3 ≤ 1) :
    Bound k (2 * wt2 k u + 2 * ds k (c + 1))
      (2 * wt2 (2 * k) u + 2 * ds (2 * k) (c + 1)) := by
  have hbase := all_carries hk ha_eq hb_eq hb
  have ha_k : ∀ i < k, a / 3 ^ i % 3 ≤ 1 := fun i hi => ha i (by omega)
  have h1 : ds k a + ds k (c + 1) ≤ 2 * wt2 k u + 2 * ds k (c + 1) := by
    rw [ds_eq_wt_binary ha_k]
    have := wt_automaton_general (k := k) (by omega : 2 * u = a + (c + 1)) ha_k
    omega
  have h2 : ds (2 * k) a + ds (2 * k) (c + 1) ≤ 2 * wt2 (2 * k) u + 2 * ds (2 * k) (c + 1) := by
    rw [ds_eq_wt_binary ha]
    have := wt_automaton_general (k := 2 * k) (by omega : 2 * u = a + (c + 1)) ha
    omega
  exact hbase.mono h1 h2

/-- Single-scale uniform cubic lower bound across both `R3.H2` (`c = 0`) and `R3.H3` (`c > 0`):
letting `W := wt2 n u + ds n (c + 1)`, `4 * (n / 2) ≤ (2 * W + 2) * ((2 * W)^2 + 2 * (2 * W) + 5)`. -/
theorem r3_even_cubic_uniform {n u a b c : ℕ}
    (ha_eq : a + c + 1 = 2 * u) (hb_eq : u ^ 2 + b + 1 = 3 ^ n * (c + 1))
    (ha : ∀ i < n, a / 3 ^ i % 3 ≤ 1) (hb : ∀ i < n, b / 3 ^ i % 3 ≤ 1) :
    let W := wt2 n u + ds n (c + 1)
    4 * (n / 2) ≤ (2 * W + 2) * ((2 * W) ^ 2 + 2 * (2 * W) + 5) := by
  have h := r3_even_cubic (k := n / 2) (by omega) ha_eq hb_eq
    (fun i hi => ha i (by omega)) hb
  have hm1 : 2 * wt2 (n / 2) u + 2 * ds (n / 2) (c + 1) ≤ 2 * (wt2 n u + ds n (c + 1)) := by
    have := wt2_mono (by omega : n / 2 ≤ n) u
    have := PrefixSquare.mono (by omega : n / 2 ≤ n) (c + 1)
    omega
  have hm2 : 2 * wt2 (2 * (n / 2)) u + 2 * ds (2 * (n / 2)) (c + 1) ≤ 2 * (wt2 n u + ds n (c + 1)) := by
    have := wt2_mono (by omega : 2 * (n / 2) ≤ n) u
    have := PrefixSquare.mono (by omega : 2 * (n / 2) ≤ n) (c + 1)
    omega
  exact h.uniform hm1 hm2

end R3Automaton
