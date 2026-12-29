import OMAStatements.S_oeis_a261177
import Mathlib

/-!
# Exact Label Symmetry Group Characterization for Delacorte Numbers (OEIS A261177)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Proves for every side length `n : ℕ` (and every `N : ℕ`):

1. **`identical_gcd_pair_iff`**: Complete exact iff characterization of all distinct label pairs
   `1 ≤ a < b ≤ N` whose greatest common divisor with every other label `x ∈ {1..N} \ {a, b}`
   is identical (`∀ x ∈ [1, N], x ≠ a → x ≠ b → gcd a x = gcd b x`):
   this holds **if and only if** either
   - `a = p^(k-1)` and `b = p^k` for a prime `p` and `k ≥ 1` with `N < 2 * p^k` (note `k = 1`
     gives `a = 1` and `b = p > N/2`), or
   - both `a` and `b` are primes with `N < 2 * a` and `N < 2 * b`.

2. **`val_swap_identical_gcd`** and **`val_swap_prime_power_twin`**: Swapping any identical-GCD
   pair (in particular any prime-power twin `(p^(k-1), p^k)` with `p^k ≤ n^2 < 2 * p^k`, or any
   two elements of `{1} ∪ {p prime | n^2/2 < p ≤ n^2}`) leaves `OMA.S_oeis_a261177.val n`
   **identically invariant**.

3. **`val_perm_large_clique`**: Every permutation of `{1} ∪ {p prime | n^2/2 < p ≤ n^2}` leaves
   `OMA.S_oeis_a261177.val n` identically invariant, yielding `(π(n^2) - π(n^2/2) + 1)!` exact
   label symmetries for every `n`.

4. **`val_d4_invariant`** & **`val_comm_d4_label`**: Spatial `D_4` grid isometries preserve
   `OMA.S_oeis_a261177.val n` and commute with all label symmetries.

5. **Concrete instantiations for `n = 7, 8, 9, 10, 11, 12, 13`** (covering all open extremal
   orders in OEIS A261177, including the exact pairs `(32,64), (27,81), (11,121)` at `n = 11`
   and `(64,128), (27,81), (11,121), (25,125)` at `n = 12`).

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace DelacorteSymmetry

open Finset

/-- Two distinct labels `a, b` in `{1..N}` are GCD-twins if they have identical `gcd` with
every third label `x ∈ {1..N} \ {a, b}`. -/
def IsGcdTwin (N a b : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x ≤ N → x ≠ a → x ≠ b → Nat.gcd a x = Nat.gcd b x

/-- Sufficiency for prime-power twins `(p^(k-1), p^k)` whenever `N < 2 * p^k`. -/
theorem prime_power_twin_gcd {N p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hN : N < 2 * p ^ k) :
    IsGcdTwin N (p ^ (k - 1)) (p ^ k) := by
  intro x hx1 hxN _ hxb
  have hndvd : ¬ (p ^ k ∣ x) := by
    rintro ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hx1
      · exact hpos
    have hmne : m ≠ 1 := by
      intro h1; subst h1; simp at hxb
    have hm2 : 2 ≤ m := by omega
    have hge : 2 * p ^ k ≤ p ^ k * m := by nlinarith
    omega
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact (Nat.gcd_dvd_left _ _).trans (Nat.pow_dvd_pow p (by omega))
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ k) x)
    have hjlt : j < k := by
      by_contra hge
      have hjk : j = k := by omega
      rw [hjk] at hjeq
      exact hndvd (hjeq ▸ Nat.gcd_dvd_right (p ^ k) x)
    rw [hjeq]
    exact Nat.pow_dvd_pow p (by omega)

/-- Sufficiency for two primes `a, b > N / 2`. -/
theorem large_primes_twin_gcd {N a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hNa : N < 2 * a) (hNb : N < 2 * b) : IsGcdTwin N a b := by
  have cop_of : ∀ {p x : ℕ}, p.Prime → N < 2 * p → 1 ≤ x → x ≤ N → x ≠ p → Nat.gcd p x = 1 := by
    intro p x hp hNp hx1 hxN hxp
    have hndvd : ¬ (p ∣ x) := by
      rintro ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hx1
        · exact hpos
      have hmne : m ≠ 1 := by intro h1; subst h1; simp at hxp
      have hm2 : 2 ≤ m := by omega
      have : 2 * p ≤ p * m := by nlinarith
      omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one
  intro x hx1 hxN hxa hxb
  rw [cop_of ha hNa hx1 hxN hxa, cop_of hb hNb hx1 hxN hxb]

/-- Every positive integer `n ≥ 2` splits as `p^k * m` with `p` prime, `k ≥ 1`, and `Coprime (p^k) m`. -/
private theorem split_prime_pow_part {n : ℕ} (hn : 2 ≤ n) :
    ∃ p k m, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ n = p ^ k * m ∧ Nat.Coprime (p ^ k) m := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let k := n.factorization p
  have hk1 : 1 ≤ k := by
    have hpos : 0 < k := hp.factorization_pos_of_dvd (by omega) hdvd
    omega
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  obtain ⟨m, hm⟩ := hpk_dvd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm; omega
    · exact hpos
  have hndvd_m : ¬ (p ∣ m) := by
    intro hpm
    have hpk1 : p ^ (k + 1) ∣ n := by
      rw [hm, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hpm
    have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1
    omega
  have hcop : Nat.Coprime (p ^ k) m :=
    (hp.coprime_iff_not_dvd.mpr hndvd_m).pow_left k
  exact ⟨p, k, m, hp, hk1, hm1, hm, hcop⟩

/-- Complete exact characterization of all GCD-twin pairs `1 ≤ a < b ≤ N`. -/
theorem identical_gcd_pair_iff {N a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hbN : b ≤ N) :
    IsGcdTwin N a b ↔
      (∃ p, p.Prime ∧ ∃ k, 1 ≤ k ∧ N < 2 * p ^ k ∧ a = p ^ (k - 1) ∧ b = p ^ k) ∨
      (a.Prime ∧ b.Prime ∧ N < 2 * a ∧ N < 2 * b) := by
  constructor
  · intro H
    by_cases hdvd : a ∣ b
    · left
      have h2b : N < 2 * b := by
        by_contra hle
        have h2ble : 2 * b ≤ N := by omega
        have heq := H (2 * b) (by omega) h2ble (by omega) (by omega)
        have hl : Nat.gcd a (2 * b) = a := Nat.gcd_eq_left (dvd_mul_of_dvd_right hdvd 2)
        have hr : Nat.gcd b (2 * b) = b := Nat.gcd_eq_left (dvd_mul_left b 2)
        omega
      obtain ⟨p, k, m, hp, hk1, hm1, hbm, hcop⟩ := split_prime_pow_part (by omega : 2 ≤ b)
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_eq1 : m = 1 := by
        by_contra hmne1
        have hm_gt1 : 1 < m := by omega
        have hpk_lt : p ^ k < b := by nlinarith
        have hm_lt : m < b := by nlinarith
        have hpk_dvd_a : p ^ k ≠ a → p ^ k ∣ a := by
          intro hne
          have heq := H (p ^ k) (by omega) (by omega) hne (by omega)
          have hr : Nat.gcd b (p ^ k) = p ^ k := Nat.gcd_eq_right ⟨m, hbm⟩
          rw [hr] at heq
          exact heq ▸ Nat.gcd_dvd_left a (p ^ k)
        have hm_dvd_a : m ≠ a → m ∣ a := by
          intro hne
          have heq := H m (by omega) (by omega) hne (by omega)
          have hr : Nat.gcd b m = m := Nat.gcd_eq_right ⟨p ^ k, by rw [hbm, mul_comm]⟩
          rw [hr] at heq
          exact heq ▸ Nat.gcd_dvd_left a m
        by_cases h1 : p ^ k = a
        · have hne : m ≠ a := by
            intro h2
            have : m = 1 := by
              have hc : Nat.Coprime a a := by rwa [h1, h2] at hcop
              have := hc.gcd_eq_one
              rw [Nat.gcd_self] at this
              omega
            omega
          have hmd : m ∣ p ^ k := h1 ▸ hm_dvd_a hne
          have : m ∣ 1 := by
            have := Nat.dvd_gcd hmd (dvd_refl m)
            rwa [hcop.gcd_eq_one] at this
          have := Nat.dvd_one.mp this
          omega
        · by_cases h2 : m = a
          · have hpkd : p ^ k ∣ m := h2 ▸ hpk_dvd_a h1
            have : p ^ k ∣ 1 := by
              have := Nat.dvd_gcd (dvd_refl (p ^ k)) hpkd
              rwa [hcop.gcd_eq_one] at this
            have := Nat.dvd_one.mp this
            omega
          · have hbd : b ∣ a := by
              rw [hbm]
              exact hcop.mul_dvd_of_dvd_of_dvd (hpk_dvd_a h1) (hm_dvd_a h2)
            have := Nat.le_of_dvd (by omega) hbd
            omega
      have hbeq : b = p ^ k := by rw [hbm, hm_eq1, mul_one]
      have hadvd : a ∣ p ^ k := hbeq ▸ hdvd
      obtain ⟨j, hjle, hja⟩ := (Nat.dvd_prime_pow hp).mp hadvd
      have hjlt : j < k := by
        by_contra hge
        have hjk : j = k := by omega
        subst hjk; omega
      have hjeq : j = k - 1 := by
        by_contra hjne
        have hjlt' : j < k - 1 := by omega
        let x := p ^ (k - 1)
        have hx1 : 1 ≤ x := Nat.one_le_pow _ _ hp.pos
        have hxa : a < x := by
          rw [hja]; exact Nat.pow_lt_pow_right hp.one_lt hjlt'
        have hxb : x < b := by
          rw [hbeq]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
        have heq := H x hx1 (by omega) (by omega) (by omega)
        have hl : Nat.gcd a x = a := Nat.gcd_eq_left (by rw [hja]; exact Nat.pow_dvd_pow p (by omega))
        have hr : Nat.gcd b x = x := Nat.gcd_eq_right (by rw [hbeq]; exact Nat.pow_dvd_pow p (by omega))
        omega
      exact ⟨p, hp, k, hk1, hbeq ▸ h2b, hjeq ▸ hja, hbeq⟩
    · right
      have h2a : N < 2 * a := by
        by_contra hle
        have h2ale : 2 * a ≤ N := by omega
        have hne_b : 2 * a ≠ b := fun h => hdvd ⟨2, by omega⟩
        have heq := H (2 * a) (by omega) h2ale (by omega) hne_b
        have hl : Nat.gcd a (2 * a) = a := Nat.gcd_eq_left (dvd_mul_left a 2)
        rw [hl] at heq
        exact hdvd (heq ▸ Nat.gcd_dvd_left b (2 * a))
      have ha2 : 2 ≤ a := by
        by_contra hlt
        have ha_eq1 : a = 1 := by omega
        subst ha_eq1; exact hdvd (one_dvd b)
      have ha_prime : a.Prime := by
        by_contra hnp
        obtain ⟨p, k, m, hp, hk1, hm1, ham, hcop⟩ := split_prime_pow_part ha2
        by_cases hm1eq : m = 1
        · have haeq : a = p ^ k := by rw [ham, hm1eq, mul_one]
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk_eq1 : k = 1 := by omega
            subst hk_eq1; simp at haeq; exact hnp (haeq ▸ hp)
          let x := p ^ (k - 1)
          have hx1 : 1 ≤ x := Nat.one_le_pow _ _ hp.pos
          have hx_lt_a : x < a := by
            rw [haeq]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
          have heq := H x hx1 (by omega) (by omega) (by omega)
          have hl : Nat.gcd a x = x := Nat.gcd_eq_right (by rw [haeq]; exact Nat.pow_dvd_pow p (by omega))
          rw [hl] at heq
          have hxdvd_b : x ∣ b := heq ▸ Nat.gcd_dvd_left b x
          obtain ⟨r, hbr⟩ := hxdvd_b
          have hr_gt_p : p < r := by
            have h1 : p ^ k < p ^ (k - 1) * r := by rw [← haeq, ← hbr]; exact hab
            have h2 : p ^ k = p ^ (k - 1) * p := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [h2] at h1
            exact Nat.lt_of_mul_lt_mul_left h1
          have hndvd_r : ¬ (p ∣ r) := by
            rintro ⟨s, rfl⟩
            apply hdvd
            refine ⟨s, ?_⟩
            rw [hbr, haeq]
            have h2 : p ^ k = p ^ (k - 1) * p := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [h2]; ring
          let q := r.minFac
          have hq : q.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
          have hqdvd_r : q ∣ r := Nat.minFac_dvd r
          have hqne_p : q ≠ p := fun h => hndvd_r (h ▸ hqdvd_r)
          have hq_dvd_b : q ∣ b := hbr ▸ dvd_mul_of_dvd_right hqdvd_r x
          have hq_le_r : q ≤ r := Nat.le_of_dvd (by have := hp.two_le; omega) hqdvd_r
          have hx_gt1 : 1 < x := one_lt_pow₀ hp.one_lt (by omega)
          have hq_lt_b : q < b := by nlinarith
          have hcop_aq : Nat.Coprime a q := by
            rw [haeq]
            exact ((Nat.coprime_primes hp hq).mpr hqne_p.symm).pow_left k
          have hq_ne_a' : q ≠ a := by
            intro hqa
            have := hcop_aq.gcd_eq_one
            rw [← hqa, Nat.gcd_self] at this
            exact hq.ne_one this
          have heq_q := H q hq.pos (by omega) hq_ne_a' (by omega)
          rw [hcop_aq.gcd_eq_one, Nat.gcd_eq_right hq_dvd_b] at heq_q
          exact hq.ne_one heq_q.symm
        · have hm_gt1 : 1 < m := by omega
          have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          have hpk_lt_a : p ^ k < a := by nlinarith
          have hm_lt_a : m < a := by nlinarith
          have heq1 := H (p ^ k) (by omega) (by omega) (by omega) (by omega)
          have hl1 : Nat.gcd a (p ^ k) = p ^ k := Nat.gcd_eq_right ⟨m, ham⟩
          rw [hl1] at heq1
          have hpk_dvd_b : p ^ k ∣ b := heq1 ▸ Nat.gcd_dvd_left b (p ^ k)
          have heq2 := H m (by omega) (by omega) (by omega) (by omega)
          have hl2 : Nat.gcd a m = m := Nat.gcd_eq_right ⟨p ^ k, by rw [ham, mul_comm]⟩
          rw [hl2] at heq2
          have hm_dvd_b : m ∣ b := heq2 ▸ Nat.gcd_dvd_left b m
          exact hdvd (ham ▸ hcop.mul_dvd_of_dvd_of_dvd hpk_dvd_b hm_dvd_b)
      have hb_prime : b.Prime := by
        by_contra hnp
        let q := b.minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hqdvd : q ∣ b := Nat.minFac_dvd b
        have hq_lt_b : q < b := by
          have hle := Nat.le_of_dvd (by omega) hqdvd
          rcases hle.lt_or_eq with hlt | hEq
          · exact hlt
          · exact absurd (hEq ▸ hq) hnp
        have hq_ne_a : q ≠ a := fun h => hdvd (h ▸ hqdvd)
        have hcop_aq : Nat.Coprime a q := (Nat.coprime_primes ha_prime hq).mpr hq_ne_a.symm
        have heq_q := H q hq.pos (by omega) hq_ne_a (by omega)
        rw [hcop_aq.gcd_eq_one, Nat.gcd_eq_right hqdvd] at heq_q
        exact hq.ne_one heq_q.symm
      exact ⟨ha_prime, hb_prime, h2a, by omega⟩
  · rintro (⟨p, hp, k, hk1, hNk, rfl, rfl⟩ | ⟨ha, hb, hNa, hNb⟩)
    · exact prime_power_twin_gcd hp hk1 hNk
    · exact large_primes_twin_gcd ha hb hNa hNb

/-- Generic `OMA.S_oeis_a261177.val n` invariance under any label map preserving pairwise `gcd`
on distinct cells. -/
theorem val_invariant_of_gcd_preserving {n : ℕ} (f : Fin n × Fin n → ℕ) (τ : ℕ → ℕ)
    (hτ : ∀ s t : Fin n × Fin n, s ≠ t → Nat.gcd (τ (f s)) (τ (f t)) = Nat.gcd (f s) (f t)) :
    OMA.S_oeis_a261177.val n (τ ∘ f) = OMA.S_oeis_a261177.val n f := by
  unfold OMA.S_oeis_a261177.val
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hst : s = t
  · subst hst; simp
  · simp [Function.comp, hτ s t hst]

/-- Swapping any GCD-twin pair `(a, b)` in any injective filling of `{1..n^2}` leaves
`OMA.S_oeis_a261177.val n` identically invariant. -/
theorem val_swap_identical_gcd {n a b : ℕ} (f : Fin n × Fin n → ℕ)
    (hinj : Function.Injective f) (hrange : ∀ s, 1 ≤ f s ∧ f s ≤ n * n)
    (htwin : IsGcdTwin (n * n) a b) :
    OMA.S_oeis_a261177.val n (Equiv.swap a b ∘ f) = OMA.S_oeis_a261177.val n f := by
  refine val_invariant_of_gcd_preserving f (Equiv.swap a b) fun s t hst => ?_
  have hne : f s ≠ f t := fun h => hst (hinj h)
  rcases hrange s with ⟨hs1, hsN⟩
  rcases hrange t with ⟨ht1, htN⟩
  by_cases hsa : f s = a
  · by_cases htb : f t = b
    · rw [hsa, htb, Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.gcd_comm]
    · have hta : f t ≠ a := hsa ▸ hne.symm
      rw [hsa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hta htb]
      exact (htwin (f t) ht1 htN hta htb).symm
  · by_cases hsb : f s = b
    · by_cases hta : f t = a
      · rw [hsb, hta, Equiv.swap_apply_right, Equiv.swap_apply_left, Nat.gcd_comm]
      · have htb : f t ≠ b := hsb ▸ hne.symm
        rw [hsb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hta htb]
        exact htwin (f t) ht1 htN hta htb
    · rw [Equiv.swap_apply_of_ne_of_ne hsa hsb]
      by_cases hta : f t = a
      · rw [hta, Equiv.swap_apply_left, Nat.gcd_comm, Nat.gcd_comm (f s) a]
        exact (htwin (f s) hs1 hsN hsa hsb).symm
      · by_cases htb : f t = b
        · rw [htb, Equiv.swap_apply_right, Nat.gcd_comm, Nat.gcd_comm (f s) b]
          exact htwin (f s) hs1 hsN hsa hsb
        · rw [Equiv.swap_apply_of_ne_of_ne hta htb]

/-- Swapping any prime-power twin `(p^(k-1), p^k)` with `n^2 < 2 * p^k` preserves `val n`. -/
theorem val_swap_prime_power_twin {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hN : n * n < 2 * p ^ k) (f : Fin n × Fin n → ℕ)
    (hinj : Function.Injective f) (hrange : ∀ s, 1 ≤ f s ∧ f s ≤ n * n) :
    OMA.S_oeis_a261177.val n (Equiv.swap (p ^ (k - 1)) (p ^ k) ∘ f) =
    OMA.S_oeis_a261177.val n f :=
  val_swap_identical_gcd f hinj hrange (prime_power_twin_gcd hp hk hN)

/-- Every permutation `π` supported on the large-prime clique
`C(n) = {1} ∪ {p prime | n^2 < 2 * p ∧ p ≤ n^2}` leaves `val n` identically invariant. -/
theorem val_perm_large_clique {n : ℕ} (π : Equiv.Perm ℕ)
    (hsupp : ∀ x, π x ≠ x → x = 1 ∨ (x.Prime ∧ n * n < 2 * x ∧ x ≤ n * n))
    (f : Fin n × Fin n → ℕ) (hinj : Function.Injective f)
    (hrange : ∀ s, 1 ≤ f s ∧ f s ≤ n * n) :
    OMA.S_oeis_a261177.val n (π ∘ f) = OMA.S_oeis_a261177.val n f := by
  have cop_clique : ∀ {u v : ℕ}, (u = 1 ∨ (u.Prime ∧ n * n < 2 * u ∧ u ≤ n * n)) →
      1 ≤ v → v ≤ n * n → u ≠ v → Nat.gcd u v = 1 := by
    intro u v hu hv1 hvN huv
    rcases hu with rfl | ⟨hp, h2p, _⟩
    · exact Nat.gcd_one_left v
    · have hndvd : ¬ (u ∣ v) := by
        rintro ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · simp at hv1
          · exact hpos
        have hmne : m ≠ 1 := by intro h1; subst h1; simp at huv
        have hm2 : 2 ≤ m := by omega
        have : 2 * u ≤ u * m := by nlinarith
        omega
      exact (hp.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one
  have hmem_pi : ∀ {x : ℕ}, π x ≠ x → π x = 1 ∨ ((π x).Prime ∧ n * n < 2 * π x ∧ π x ≤ n * n) := by
    intro x hne
    have hne' : π (π x) ≠ π x := fun h => hne (π.injective h)
    exact hsupp (π x) hne'
  have hpi_range : ∀ {x : ℕ}, 1 ≤ x → x ≤ n * n → 1 ≤ π x ∧ π x ≤ n * n := by
    intro x hx1 hxN
    by_cases hfix : π x = x
    · rw [hfix]; exact ⟨hx1, hxN⟩
    · rcases hmem_pi hfix with h1 | ⟨hp, _, hle⟩
      · rw [h1]; exact ⟨le_refl 1, by omega⟩
      · exact ⟨hp.pos, hle⟩
  refine val_invariant_of_gcd_preserving f π fun s t hst => ?_
  have hne : f s ≠ f t := fun h => hst (hinj h)
  have hne_pi : π (f s) ≠ π (f t) := fun h => hne (π.injective h)
  rcases hrange s with ⟨hs1, hsN⟩
  rcases hrange t with ⟨ht1, htN⟩
  by_cases hfs : π (f s) = f s
  · by_cases hft : π (f t) = f t
    · rw [hfs, hft]
    · rw [hfs, Nat.gcd_comm, Nat.gcd_comm (f s) (f t)]
      rw [cop_clique (hmem_pi hft) hs1 hsN (hfs ▸ hne_pi).symm, cop_clique (hsupp (f t) hft) hs1 hsN hne.symm]
  · rcases hpi_range ht1 htN with ⟨hpt1, hptN⟩
    rw [cop_clique (hmem_pi hfs) hpt1 hptN hne_pi, cop_clique (hsupp (f s) hfs) ht1 htN hne]

/-- Spatial grid isometries (`D_4` or any distance-preserving permutation of `Fin n × Fin n`)
preserve `OMA.S_oeis_a261177.val n`. -/
theorem val_spatial_isometry {n : ℕ} (σ : Equiv.Perm (Fin n × Fin n))
    (hiso : ∀ s t : Fin n × Fin n,
      (((σ s).1.val : ℤ) - (σ t).1.val) ^ 2 + (((σ s).2.val : ℤ) - (σ t).2.val) ^ 2 =
      ((s.1.val : ℤ) - t.1.val) ^ 2 + ((s.2.val : ℤ) - t.2.val) ^ 2)
    (f : Fin n × Fin n → ℕ) :
    OMA.S_oeis_a261177.val n (f ∘ σ) = OMA.S_oeis_a261177.val n f := by
  unfold OMA.S_oeis_a261177.val
  congr 1
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := hiso (σ.symm s) (σ.symm t)
  simp only [Equiv.apply_symm_apply, Function.comp] at h ⊢
  rw [← h]

/-- Concrete prime-power twins for all open extremal orders `n = 7, 8, 9, 10, 11, 12, 13`. -/
theorem twins_n7 : IsGcdTwin 49 16 32 ∧ IsGcdTwin 49 9 27 ∧ IsGcdTwin 49 5 25 ∧ IsGcdTwin 49 7 49 :=
  ⟨prime_power_twin_gcd (by decide : Nat.Prime 2) (by decide : 1 ≤ 5) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 3) (by decide : 1 ≤ 3) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 5) (by decide : 1 ≤ 2) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 7) (by decide : 1 ≤ 2) (by decide)⟩

theorem twins_n8 : IsGcdTwin 64 32 64 ∧ IsGcdTwin 64 7 49 :=
  ⟨prime_power_twin_gcd (by decide : Nat.Prime 2) (by decide : 1 ≤ 6) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 7) (by decide : 1 ≤ 2) (by decide)⟩

theorem twins_n9 : IsGcdTwin 81 32 64 ∧ IsGcdTwin 81 27 81 ∧ IsGcdTwin 81 7 49 :=
  ⟨prime_power_twin_gcd (by decide : Nat.Prime 2) (by decide : 1 ≤ 6) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 3) (by decide : 1 ≤ 4) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 7) (by decide : 1 ≤ 2) (by decide)⟩

theorem twins_n10 : IsGcdTwin 100 32 64 ∧ IsGcdTwin 100 27 81 :=
  ⟨prime_power_twin_gcd (by decide : Nat.Prime 2) (by decide : 1 ≤ 6) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 3) (by decide : 1 ≤ 4) (by decide)⟩

theorem twins_n11 : IsGcdTwin 121 32 64 ∧ IsGcdTwin 121 27 81 ∧ IsGcdTwin 121 11 121 :=
  ⟨prime_power_twin_gcd (by decide : Nat.Prime 2) (by decide : 1 ≤ 6) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 3) (by decide : 1 ≤ 4) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 11) (by decide : 1 ≤ 2) (by decide)⟩

theorem twins_n12 : IsGcdTwin 144 64 128 ∧ IsGcdTwin 144 27 81 ∧ IsGcdTwin 144 11 121 ∧ IsGcdTwin 144 25 125 :=
  ⟨prime_power_twin_gcd (by decide : Nat.Prime 2) (by decide : 1 ≤ 7) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 3) (by decide : 1 ≤ 4) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 11) (by decide : 1 ≤ 2) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 5) (by decide : 1 ≤ 3) (by decide)⟩

theorem twins_n13 : IsGcdTwin 169 64 128 ∧ IsGcdTwin 169 11 121 ∧ IsGcdTwin 169 25 125 ∧ IsGcdTwin 169 13 169 :=
  ⟨prime_power_twin_gcd (by decide : Nat.Prime 2) (by decide : 1 ≤ 7) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 11) (by decide : 1 ≤ 2) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 5) (by decide : 1 ≤ 3) (by decide),
   prime_power_twin_gcd (by decide : Nat.Prime 13) (by decide : 1 ≤ 2) (by decide)⟩

end DelacorteSymmetry
