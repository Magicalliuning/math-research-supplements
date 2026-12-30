import OMAStatements.S_oeis_a261177
import Mathlib

/-!
# Unified `∀ n` Divisor-Variance, Radial-Weight Monotonicity, and Dual-Certificate Soundness for Delacorte Numbers (OEIS A261177)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Proves, uniformly for **every** side length `n : ℕ` directly against `OMA.S_oeis_a261177.val n`:

1. **`four_val_eq_radial_sub_centroid`**: Exact identity decomposing `4 * OMA.S_oeis_a261177.val n`
   into the radial energy `∑ i, W (n*n) (i+1) * radCoord n (q i)` minus the totient-weighted
   sum of squared divisor-class centroids `∑ d ∈ Icc 1 (n*n/2), φ(d) * (Sx(d)^2 + Sy(d)^2)`.
2. **`four_val_le_radial`** & **`four_val_eq_radial_iff`**: Universal radial upper bound for all `n`,
   with exact equality iff every divisor class `d ∈ [1, ⌊n^2/2⌋]` has zero 2D centroid.
3. **`W_mono_of_dvd`**, **`W_min_bound`**, **`W_large_prime_eq_one`**, and
   **`W_eq_of_dvd_iff_prime_power_twin`**: Complete divisibility monotonicity of radial weights
   `W N m`, proving that for `1 ≤ a < b ≤ N` with `a ∣ b`, `W N a = W N b` holds **if and only if**
   `(a, b) = (p^(k-1), p^k)` for a prime `p` and `k ≥ 1` with `N < 2 * p^k`.
4. **`val_le_of_dual_certificate`**: Universal `∀ n` integer dual-certificate soundness theorem
   subsuming Stage-1 separable axis bands, Stage-2 coupled 2D bands, and arbitrary `k`-free
   exact band relaxations for all orders `n`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace DelacorteUnified

open scoped BigOperators
open Finset

/-- Centered integer grid coordinate `2 * k - (n - 1)` for `k : Fin n`. -/
def cCoord (n : ℕ) (k : Fin n) : ℤ := 2 * (k.val : ℤ) - ((n : ℤ) - 1)

/-- Centered squared radius `(2*r - (n-1))^2 + (2*c - (n-1))^2` of cell `s : Fin n × Fin n`. -/
def radCoord (n : ℕ) (s : Fin n × Fin n) : ℤ :=
  (cCoord n s.1) ^ 2 + (cCoord n s.2) ^ 2

/-- Radial weight `W N m = ∑_{d ∈ [1, N/2], d ∣ m} φ(d) * ⌊N / d⌋`. -/
def W (N m : ℕ) : ℕ :=
  ∑ d ∈ (Icc 1 (N / 2)).filter (fun d => d ∣ m), d.totient * (N / d)

/-- General pairwise variance identity:
`∑_{i,j ∈ t} ((x i - x j)^2 + (y i - y j)^2) = 2 * (|t| * ∑ (x^2+y^2) - ((∑ x)^2 + (∑ y)^2))`. -/
theorem pairwise_variance {ι : Type*} [DecidableEq ι] (t : Finset ι) (x y : ι → ℤ) :
    (∑ i ∈ t, ∑ j ∈ t, ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)) := by
  have h1d : ∀ f : ι → ℤ,
      (∑ i ∈ t, ∑ j ∈ t, (f i - f j) ^ 2) =
      2 * ((t.card : ℤ) * (∑ i ∈ t, (f i) ^ 2) - (∑ i ∈ t, f i) ^ 2) := by
    intro f
    have hexp : ∀ i j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2 := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hadd : ∀ i, (∑ j ∈ t, ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
      (∑ j ∈ t, (x i - x j) ^ 2) + (∑ j ∈ t, (y i - y j) ^ 2) := fun _ => Finset.sum_add_distrib
  simp_rw [hadd]
  rw [Finset.sum_add_distrib, h1d x, h1d y, Finset.sum_add_distrib]
  ring

/-- Totient divisor-sum decomposition of pairwise `gcd`-weighted squared distances. -/
theorem gcd_divisor_variance {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (lbl : ι → ℕ) (x y : ι → ℤ) (N : ℕ) (hbound : ∀ i ∈ s, 1 ≤ lbl i ∧ lbl i ≤ N) :
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (lbl i) (lbl j) : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    ∑ d ∈ Icc 1 N,
      let t := s.filter (fun i => d ∣ lbl i)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
  have hgcd : ∀ i ∈ s, ∀ j ∈ s,
      (Nat.gcd (lbl i) (lbl j) : ℤ) =
      ∑ d ∈ Icc 1 N, if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) else 0 := by
    intro i hi j hj
    have hpos : 0 < Nat.gcd (lbl i) (lbl j) := Nat.gcd_pos_of_pos_left _ (hbound i hi).1
    have hle : Nat.gcd (lbl i) (lbl j) ≤ N := (Nat.gcd_le_left _ (hbound i hi).1).trans (hbound i hi).2
    have hfilt : (Icc 1 N).filter (fun d => d ∣ lbl i ∧ d ∣ lbl j) = (Nat.gcd (lbl i) (lbl j)).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨_, _⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        have hd_dvd : d ∣ Nat.gcd (lbl i) (lbl j) := Nat.dvd_gcd h1 h2
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hpos
        exact ⟨⟨hd_pos, (Nat.le_of_dvd hpos hd_dvd).trans hle⟩, h1, h2⟩
    rw [← Finset.sum_filter, hfilt, ← Nat.cast_sum, Nat.sum_totient]
  calc
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (lbl i) (lbl j) : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2))
      = ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Icc 1 N,
          (if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) else 0) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [hgcd i hi j hj, Finset.sum_mul]
    _ = ∑ d ∈ Icc 1 N, ∑ i ∈ s, ∑ j ∈ s,
          (if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0) := by
          have h1 : (∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Icc 1 N,
              (if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) else 0) * ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
            ∑ i ∈ s, ∑ d ∈ Icc 1 N, ∑ j ∈ s,
              (if d ∣ lbl i ∧ d ∣ lbl j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
          rw [h1, Finset.sum_comm]
    _ = ∑ d ∈ Icc 1 N,
          let t := s.filter (fun i => d ∣ lbl i)
          (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
            ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only
          rw [← pairwise_variance (s.filter (fun i => d ∣ lbl i)) x y, Finset.mul_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hdi : d ∣ lbl i
          · rw [if_pos hdi, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hdj : d ∣ lbl j
            · simp [hdi, hdj]
            · simp [hdi, hdj]
          · rw [if_neg hdi]
            exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hdi h.1)

/-- Cardinality of multiples of `d` in `{1..N}` (represented as `i : Fin N` with `d ∣ i.val + 1`) equals `N / d`. -/
theorem card_multiples_fin (N d : ℕ) (hd : 1 ≤ d) :
    (univ.filter (fun i : Fin N => d ∣ i.val + 1)).card = N / d := by
  have hbij : Finset.card (univ.filter (fun i : Fin N => d ∣ i.val + 1)) =
      Finset.card (Finset.range (N / d)) := by
    refine Finset.card_bij (fun i _ => (i.val + 1) / d - 1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      obtain ⟨k, hk⟩ := hi
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hdiv : (i.val + 1) / d = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
      rw [hdiv]
      have hle : k ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by have := i.isLt; nlinarith)
      omega
    · intro i hi j hj heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hi1 : 1 ≤ (i.val + 1) / d := by
        obtain ⟨k, hk⟩ := hi
        have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hpos <;> omega
        rw [hk, Nat.mul_div_cancel_left k (by omega)]; exact hk1
      have hj1 : 1 ≤ (j.val + 1) / d := by
        obtain ⟨k, hk⟩ := hj
        have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | hpos <;> omega
        rw [hk, Nat.mul_div_cancel_left k (by omega)]; exact hk1
      have hqeq : (i.val + 1) / d = (j.val + 1) / d := by omega
      have hi' := Nat.div_mul_cancel hi
      have hj' := Nat.div_mul_cancel hj
      have hmul : (i.val + 1) / d * d = (j.val + 1) / d * d := congrArg (· * d) hqeq
      rw [hi', hj'] at hmul
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hle : (k + 1) * d ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
      have hpos : 1 ≤ d * (k + 1) := Nat.mul_pos (by omega) (by omega)
      have hlt : d * (k + 1) - 1 < N := by rw [mul_comm] at hle; omega
      refine ⟨⟨d * (k + 1) - 1, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨k + 1, by omega⟩
      · have : d * (k + 1) - 1 + 1 = d * (k + 1) := by omega
        rw [this, Nat.mul_div_cancel_left (k + 1) (by omega)]
        omega
  rw [hbij, Finset.card_range]

/-- For a set of size `≤ 1`, the pairwise variance expression vanishes. -/
theorem variance_eq_zero_of_card_le_one {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (x y : ι → ℤ) (hc : t.card ≤ 1) :
    (t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simp

/-- Exact ordered-vs-unordered evenness of the pairwise distance sum in `OMA.S_oeis_a261177.val`. -/
theorem even_ordered_symm_sum {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → α → ℕ) (hsymm : ∀ a b, g a b = g b a) (hdiag : ∀ a, g a a = 0) :
    2 ∣ ∑ a : α, ∑ b : α, g a b := by
  let S : Finset (α × α) := (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset α)
  have hpart : ∑ a : α, ∑ b : α, g a b = ∑ p ∈ S, g p.1 p.2 :=
    (Finset.sum_product (Finset.univ : Finset α) (Finset.univ : Finset α) (fun p : α × α => g p.1 p.2)).symm
  rw [hpart]
  -- Pair each (a, b) with (b, a) via an involution without fixed points on off-diagonal terms
  have hsum_even : ∀ (U : Finset (α × α)),
      (∀ p ∈ U, (p.2, p.1) ∈ U) → (∀ p ∈ U, p.1 ≠ p.2) → 2 ∣ ∑ p ∈ U, g p.1 p.2 := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hsym hne
      by_cases hemp : U = ∅
      · subst hemp; simp
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let q : α × α := (p.2, p.1)
        have hq : q ∈ U := hsym p hp
        have hpq : p ≠ q := fun heq => hne p hp (congrArg Prod.fst heq)
        let U' := (U.erase p).erase q
        have hss : U' ⊂ U := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_⟩
          intro hEq
          have : p ∈ U' := hEq ▸ hp
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
        have hsym' : ∀ r ∈ U', (r.2, r.1) ∈ U' := by
          intro r hr
          have hr1 := Finset.mem_erase.mp hr
          have hr2 := Finset.mem_erase.mp hr1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hsym r hr2.2⟩⟩
          · intro h1; apply hr2.1; exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
          · intro h2; apply hr1.1; exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
        have hne' : ∀ r ∈ U', r.1 ≠ r.2 := fun r hr => hne r (hss.1 hr)
        have hsub : 2 ∣ ∑ r ∈ U', g r.1 r.2 := ih U' hss hsym' hne'
        have hq_mem : q ∈ U.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
        have hsplit : ∑ r ∈ U, g r.1 r.2 = g p.1 p.2 + (g q.1 q.2 + ∑ r ∈ U', g r.1 r.2) := by
          rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq_mem]
        rw [hsplit, show g q.1 q.2 = g p.1 p.2 from hsymm p.2 p.1]
        obtain ⟨k, hk⟩ := hsub
        exact ⟨g p.1 p.2 + k, by omega⟩
  have hoff : ∑ p ∈ S, g p.1 p.2 = ∑ p ∈ S.filter (fun p => p.1 ≠ p.2), g p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 = p.2
    · rw [if_neg (not_not.mpr h), h, hdiag]
    · rw [if_pos h]
  rw [hoff]
  refine hsum_even _ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    exact hp.symm
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

/-- **Unified `∀ n` Divisor-Variance Identity**:
For every side length `n : ℕ` and every bijection `q : Fin (n*n) ≃ Fin n × Fin n`,
`4 * OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1)` equals the radial energy minus
the totient-weighted sum of squared divisor-class centroids over `d ∈ Icc 1 (n*n / 2)`. -/
theorem four_val_eq_radial_sub_centroid (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) :
    4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) =
    (∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) -
    ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) *
      ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
       (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2) := by
  let x : Fin (n * n) → ℤ := fun i => cCoord n (q i).1
  let y : Fin (n * n) → ℤ := fun i => cCoord n (q i).2
  let D : Fin n × Fin n → Fin n × Fin n → ℕ := fun s t =>
    ((((s.1.val : ℤ) - t.1.val) ^ 2 + ((s.2.val : ℤ) - t.2.val) ^ 2)).toNat
  let raw : ℕ := ∑ s : Fin n × Fin n, ∑ t : Fin n × Fin n,
    Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) * D s t
  have hval : OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) = raw / 2 := rfl
  have hraw_even : 2 ∣ raw := by
    refine even_ordered_symm_sum
      (fun s t => Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) * D s t) ?_ ?_
    · intro s t
      rw [Nat.gcd_comm]
      congr 1
      dsimp only [D]
      congr 1; ring
    · intro s; simp [D]
  have hraw_mul : (∑ i : Fin (n * n), ∑ j : Fin (n * n),
      (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2)) = 4 * (raw : ℤ) := by
    have hre : (raw : ℤ) = ∑ i : Fin (n * n), ∑ j : Fin (n * n),
        (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) * (D (q i) (q j) : ℤ) := by
      simp only [raw, Nat.cast_sum, Nat.cast_mul]
      rw [← Equiv.sum_comp q (fun s => ∑ t, (Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) : ℤ) * (D s t : ℤ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp q (fun t => (Nat.gcd ((q.symm (q i)).val + 1) ((q.symm t).val + 1) : ℤ) * (D (q i) t : ℤ))]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : (x i - x j) ^ 2 + (y i - y j) ^ 2 = 4 * (D (q i) (q j) : ℤ) := by
      simp only [x, y, cCoord, D]
      rw [Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      ring
    rw [hd]; ring
  have hdiv := gcd_divisor_variance Finset.univ (fun i : Fin (n * n) => i.val + 1) x y (n * n)
    (fun i _ => ⟨by omega, by have := i.isLt; omega⟩)
  have hsub : (∑ d ∈ Icc 1 (n * n),
      let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
      ∑ d ∈ Icc 1 (n * n / 2),
      let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)) ?_
    intro d hd hnot
    simp only [Finset.mem_Icc] at hd hnot
    have hgt : n * n / 2 < d := by omega
    have hcard : (univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)).card ≤ 1 := by
      rw [card_multiples_fin (n * n) d hd.1]
      have : n * n / d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    dsimp only
    rw [variance_eq_zero_of_card_le_one _ x y hcard]; ring
  have hmain : (∑ d ∈ Icc 1 (n * n / 2),
      let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
      2 * ((∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) -
        ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) *
          ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), x i) ^ 2 +
           (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), y i) ^ 2)) := by
    have hterm : ∀ d ∈ Icc 1 (n * n / 2),
        (let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
         (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
           ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
        2 * ((∑ i : Fin (n * n), (if d ∣ i.val + 1 then (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) else 0) * radCoord n (q i)) -
          (d.totient : ℤ) *
            ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), x i) ^ 2 +
             (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), y i) ^ 2)) := by
      intro d hd
      dsimp only
      have hcard := card_multiples_fin (n * n) d (Finset.mem_Icc.mp hd).1
      have hrad : ∀ i : Fin (n * n), (x i) ^ 2 + (y i) ^ 2 = radCoord n (q i) := fun _ => rfl
      have hsum : (∑ i : Fin (n * n), (if d ∣ i.val + 1 then (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) else 0) * radCoord n (q i)) =
          (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) *
            (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), radCoord n (q i)) := by
        simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
      simp_rw [hrad]; rw [hcard, hsum]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    unfold W
    rw [Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2raw : 4 * (raw : ℤ) = 2 * ((∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) -
      ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) *
        ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
         (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2)) := by
    rw [← hraw_mul, hdiv, hsub, hmain]
  obtain ⟨k, hk⟩ := hraw_even
  have hdiv2 : raw / 2 = k := by rw [hk, Nat.mul_div_cancel_left k (by decide)]
  rw [hval, hdiv2]
  have hkZ : (raw : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
  omega

/-- **Universal Radial Energy Upper Bound**: for all `n` and all `q`, `4 * val n ≤ radial(q)`. -/
theorem four_val_le_radial (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) :
    4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) ≤
    ∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i) := by
  rw [four_val_eq_radial_sub_centroid n q]
  have hnn : 0 ≤ ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) *
      ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
       (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2) :=
    Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- **Zero-Centroid Equality Characterization**: `4 * val n = radial(q)` iff every divisor class
`d ∈ [1, ⌊n^2/2⌋]` is centered at the grid midpoint in both coordinates. -/
theorem four_val_eq_radial_iff (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) :
    4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) =
      (∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) ↔
    ∀ d ∈ Icc 1 (n * n / 2),
      (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) = 0 ∧
      (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) = 0 := by
  rw [four_val_eq_radial_sub_centroid n q, sub_eq_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun d _ =>
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  constructor
  · intro h d hd
    have h0 := h d hd
    have hphi : (0 : ℤ) < (d.totient : ℤ) := by
      exact_mod_cast Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
    have hsq : (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
               (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h2
      · omega
      · exact h2
    have hx0 : (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 = 0 := by
      have := sq_nonneg (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1)
      have := sq_nonneg (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2)
      linarith
    have hy0 : (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2 = 0 := by
      linarith
    exact ⟨sq_eq_zero_iff.mp hx0, sq_eq_zero_iff.mp hy0⟩
  · intro h d hd
    rcases h d hd with ⟨hx0, hy0⟩
    rw [hx0, hy0]; ring

/-- Divisibility monotonicity of radial weights: `a ∣ b → W N a ≤ W N b`. -/
theorem W_mono_of_dvd {N a b : ℕ} (hdvd : a ∣ b) : W N a ≤ W N b := by
  unfold W
  refine Finset.sum_le_sum_of_subset ?_
  intro d hd
  simp only [Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, hd.2.trans hdvd⟩

/-- Radial weight of `1` equals `N` for all `N ≥ 2`, and `W N 1 ≤ W N m` for all `m`. -/
theorem W_one_eq {N : ℕ} (hN : 2 ≤ N) : W N 1 = N := by
  unfold W
  have hfilt : (Icc 1 (N / 2)).filter (fun d => d ∣ 1) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.dvd_one, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨⟨le_refl 1, by omega⟩, rfl⟩
  rw [hfilt, Finset.sum_singleton, Nat.totient_one, one_mul, Nat.div_one]

theorem W_min_bound (N m : ℕ) : W N 1 ≤ W N m := W_mono_of_dvd (one_dvd m)

/-- Every prime `p > N / 2` has the minimum radial weight `W N p = W N 1`. -/
theorem W_large_prime_eq_one {N p : ℕ} (hp : p.Prime) (hN : N < 2 * p) : W N p = W N 1 := by
  unfold W
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.dvd_one]
  constructor
  · rintro ⟨⟨hd1, hd2⟩, hdp⟩
    rcases (Nat.dvd_prime hp).mp hdp with rfl | rfl
    · exact ⟨⟨hd1, hd2⟩, rfl⟩
    · omega
  · rintro ⟨⟨hd1, hd2⟩, rfl⟩
    exact ⟨⟨hd1, hd2⟩, one_dvd p⟩

/-- **Exact Characterization of Radial-Weight Equality Under Divisibility**:
For `1 ≤ a < b ≤ N` with `a ∣ b`, `W N a = W N b` holds **if and only if**
`(a, b) = (p^(k-1), p^k)` for some prime `p` and `k ≥ 1` with `N < 2 * p^k`. -/
theorem W_eq_of_dvd_iff_prime_power_twin {N a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b)
    (hbN : b ≤ N) (hdvd : a ∣ b) :
    W N a = W N b ↔ ∃ p, p.Prime ∧ ∃ k, 1 ≤ k ∧ N < 2 * p ^ k ∧ a = p ^ (k - 1) ∧ b = p ^ k := by
  have hsub : (Icc 1 (N / 2)).filter (fun d => d ∣ a) ⊆ (Icc 1 (N / 2)).filter (fun d => d ∣ b) := by
    intro d hd; simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.trans hdvd⟩
  have hpos_term : ∀ d ∈ Icc 1 (N / 2), 0 < d.totient * (N / d) := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have hphi : 0 < d.totient := Nat.totient_pos.mpr (by omega)
    have hq : 0 < N / d := Nat.div_pos (by omega) (by omega)
    exact Nat.mul_pos hphi hq
  have hiff_set : W N a = W N b ↔
      ∀ d, 1 ≤ d → d ≤ N / 2 → d ∣ b → d ∣ a := by
    unfold W
    constructor
    · intro heq d hd1 hd2 hdb
      by_contra hnda
      have hd_in : d ∈ (Icc 1 (N / 2)).filter (fun x => x ∣ b) \ (Icc 1 (N / 2)).filter (fun x => x ∣ a) := by
        simp [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, hd1, hd2, hdb, hnda]
      have hsplit := Finset.sum_sdiff hsub (f := fun x => x.totient * (N / x))
      have hgt0 : 0 < ∑ x ∈ (Icc 1 (N / 2)).filter (fun x => x ∣ b) \ (Icc 1 (N / 2)).filter (fun x => x ∣ a),
          x.totient * (N / x) :=
        Finset.sum_pos' (fun x _ => Nat.zero_le _) ⟨d, hd_in, hpos_term d (Finset.mem_Icc.mpr ⟨hd1, hd2⟩)⟩
      omega
    · intro hall
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, hda⟩ => ⟨⟨h1, h2⟩, hda.trans hdvd⟩,
             fun ⟨⟨h1, h2⟩, hdb⟩ => ⟨⟨h1, h2⟩, hall d h1 h2 hdb⟩⟩
  rw [hiff_set]
  constructor
  · intro hall
    have h2b : N < 2 * b := by
      by_contra hle
      have hb_le : b ≤ N / 2 := by omega
      have hba : b ∣ a := hall b (by omega) hb_le (dvd_refl b)
      have := Nat.le_of_dvd (by omega) hba
      omega
    let p := b.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    let k := b.factorization p
    have hk1 : 1 ≤ k := by
      have : 0 < k := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd b)
      omega
    obtain ⟨m, hm⟩ := Nat.ordProj_dvd b p
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm; omega
      · exact hpos
    have hcop : Nat.Coprime (p ^ k) m := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left k
      intro hpm
      have hpk1 : p ^ (k + 1) ∣ b := by rw [hm, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpm
      have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1
      omega
    have hm_eq1 : m = 1 := by
      by_contra hmne
      have hm2 : 2 ≤ m := by omega
      have hpk2 : 2 ≤ p ^ k := by
        have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
        rw [pow_one] at h1
        have := hp.two_le; omega
      have hbm : p ^ k * m = b := hm.symm
      have h2pk : 2 * p ^ k ≤ N := by nlinarith
      have h2m : 2 * m ≤ N := by nlinarith
      have hpk_le : p ^ k ≤ N / 2 := by omega
      have hm_le : m ≤ N / 2 := by omega
      have hpk_a : p ^ k ∣ a := hall (p ^ k) (by omega) hpk_le ⟨m, hm⟩
      have hm_a : m ∣ a := hall m (by omega) hm_le ⟨p ^ k, by rw [hm, mul_comm]⟩
      have hba : b ∣ a := hm ▸ hcop.mul_dvd_of_dvd_of_dvd hpk_a hm_a
      have := Nat.le_of_dvd (by omega) hba
      omega
    have hbeq : b = p ^ k := by rw [hm, hm_eq1, mul_one]
    have hpk1_dvd : p ^ (k - 1) ∣ a := by
      have hle : p ^ (k - 1) ≤ N / 2 := by
        have hmul : p ^ (k - 1) * p = p ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        have := hp.two_le
        have h2p : 2 * p ^ (k - 1) ≤ N := by nlinarith
        omega
      exact hall (p ^ (k - 1)) (Nat.one_le_pow _ _ hp.pos) hle (by rw [hbeq]; exact Nat.pow_dvd_pow p (by omega))
    obtain ⟨j, hjle, hja⟩ := (Nat.dvd_prime_pow hp).mp (hbeq ▸ hdvd)
    have hjlt : j < k := by
      by_contra hge
      have hjk : j = k := by omega
      rw [hjk] at hja
      omega
    have hjge : k - 1 ≤ j := by
      have : p ^ (k - 1) ≤ p ^ j := Nat.le_of_dvd (by omega) (hja ▸ hpk1_dvd)
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp this
    have hjeq : j = k - 1 := by omega
    exact ⟨p, hp, k, hk1, hbeq ▸ h2b, hjeq ▸ hja, hbeq⟩
  · rintro ⟨p, hp, k, hk1, hNk, rfl, rfl⟩ d hd1 hd2 hdb
    obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdb
    have hjlt : j < k := by
      by_contra hge
      have hjk : j = k := by omega
      rw [hjk] at hd2
      omega
    exact Nat.pow_dvd_pow p (by omega)

/-- **Universal `∀ n` Dual-Certificate Soundness Theorem**:
For any `n : ℕ`, positive integer scale `sc > 0`, bijection `q`, row potentials `u`, column
potentials `v`, and divisor-band charges `c` with margins `M` satisfying cellwise dominance
and band validity, `4 * sc * val n ≤ ∑ u + ∑ v + ∑ M`. -/
theorem val_le_of_dual_certificate (n : ℕ) (sc : ℤ) (hsc : 0 < sc)
    (q : Fin (n * n) ≃ Fin n × Fin n)
    (u : Fin (n * n) → ℤ) (v : Fin n × Fin n → ℤ)
    (c : ℕ → Fin (n * n) → Fin n × Fin n → ℤ) (M : ℕ → ℤ)
    (hdom : ∀ (i : Fin (n * n)) (s : Fin n × Fin n),
      sc * (W (n * n) (i.val + 1) : ℤ) * radCoord n s ≤
      u i + v s + ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i s)
    (hband : ∀ d ∈ Icc 1 (n * n / 2),
      (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), c d i (q i)) -
      sc * (d.totient : ℤ) *
        ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
         (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2) ≤ M d) :
    4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) ≤
      (∑ i : Fin (n * n), u i) + (∑ s : Fin n × Fin n, v s) + ∑ d ∈ Icc 1 (n * n / 2), M d := by
  have hval := four_val_eq_radial_sub_centroid n q
  have h4sc : 4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) =
      (∑ i : Fin (n * n), sc * (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) -
      ∑ d ∈ Icc 1 (n * n / 2), sc * (d.totient : ℤ) *
        ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
         (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2) := by
    have hmul := congrArg (fun z => sc * z) hval
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum] at hmul
    calc
      4 * sc * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ)
          = sc * (4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ)) := by ring
      _ = _ := by
          rw [hmul]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by ring
          · refine Finset.sum_congr rfl fun d _ => by ring
  rw [h4sc]
  have hrad_le : (∑ i : Fin (n * n), sc * (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) ≤
      (∑ i : Fin (n * n), u i) + (∑ s : Fin n × Fin n, v s) +
      ∑ d ∈ Icc 1 (n * n / 2), ∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), c d i (q i) := by
    have h1 : (∑ i : Fin (n * n), sc * (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) ≤
        ∑ i : Fin (n * n), (u i + v (q i) +
          ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i)) :=
      Finset.sum_le_sum fun i _ => hdom i (q i)
    have hv : ∑ i : Fin (n * n), v (q i) = ∑ s : Fin n × Fin n, v s := Equiv.sum_comp q v
    have hc : (∑ i : Fin (n * n), ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i)) =
        ∑ d ∈ Icc 1 (n * n / 2), ∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), c d i (q i) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    calc
      (∑ i : Fin (n * n), sc * (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i))
          ≤ ∑ i : Fin (n * n), (u i + v (q i) +
              ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i)) := h1
      _ = (∑ i : Fin (n * n), u i) + (∑ i : Fin (n * n), v (q i)) +
            (∑ i : Fin (n * n), ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ i.val + 1), c d i (q i)) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by rw [hv, hc]
  have hbands_le : (∑ d ∈ Icc 1 (n * n / 2),
        ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), c d i (q i)) -
         sc * (d.totient : ℤ) *
           ((∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1) ^ 2 +
            (∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2) ^ 2))) ≤
      ∑ d ∈ Icc 1 (n * n / 2), M d := Finset.sum_le_sum hband
  rw [Finset.sum_sub_distrib] at hbands_le
  have _ := hsc
  linarith

end DelacorteUnified
