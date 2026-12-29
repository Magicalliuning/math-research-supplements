import Mathlib
import OMAStatements.S_oeis_a261177
import DelacorteUnified

/-!
# Universal `∀ n` Extremal & Discrete-Calculus Theorems for OEIS A261177 (Delacorte Numbers)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Directly in the exact upstream `OMA.S_oeis_a261177.val n` / `OMA.S_oeis_a261177.a n` definition,
this module proves four universal (`∀ n : ℕ`) structural theorems with zero sorry and standard
axioms only:

1. **`four_val_swap_sub` (Exact Discrete Gradient / Pairwise Swap Identity)**:
   Closed-form identity for `4 * (val n (swap a b) - val n q)` separating the radial-energy
   gain `(W(a) - W(b)) * (R(q b) - R(q a))` from the symmetric difference of active divisor bands
   `{d ≤ n²/2 : d ∣ a, d ∤ b}` and `{d ≤ n²/2 : d ∣ b, d ∤ a}`.
2. **`four_val_swap_of_dvd` (One-Sided Divisibility Swap Formula)**:
   When `(a + 1) ∣ (b + 1)`, the `{d ∣ a+1, d ∤ b+1}` term vanishes identically.
3. **`four_val_le_radial_sub_even_parity` (Exact Even-`n` Centroid-Parity Deficit)**:
   For every even `n : ℕ` and every bijection `q`, every divisor `d ∈ [1, n²/2]` with odd
   multiplicity `⌊n²/d⌋` has odd X- and Y-centroids, yielding an unconditional
   `2 * ∑_{d odd mult} φ(d)` improvement over the pure radial bound.
4. **`four_a_le_rearrangement_sub_even_parity` (Universal Sorted Rearrangement Bound on `a(n)`)**:
   Combines the Hardy–Littlewood–Pólya rearrangement inequality (`Monotone.sum_mul_le_sum_mul`)
   with the even-`n` parity deficit to give a closed-form universal upper bound on
   `4 * OMA.S_oeis_a261177.a n` for every `n : ℕ`.
-/

namespace DelacorteExtremal

open Finset DelacorteUnified

/-- Centered X-centroid of multiples of `d` under bijection `q`. -/
def Sx (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).1

/-- Centered Y-centroid of multiples of `d` under bijection `q`. -/
def Sy (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1), cCoord n (q i).2

/-- Even-`n` universal odd-multiplicity centroid parity deficit `2 * ∑_{d ≤ N/2, odd(N/d)} φ(d)`. -/
def evenParityDeficit (n : ℕ) : ℤ :=
  if n % 2 = 0 then
    2 * ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => (n * n / d) % 2 = 1), (d.totient : ℤ)
  else 0

private lemma sum_swap_filter {n : ℕ} (q : Fin (n * n) ≃ Fin n × Fin n)
    (a b : Fin (n * n)) (hab : a ≠ b) (d : ℕ) (f : Fin n × Fin n → ℤ) :
    let q' : Fin (n * n) ≃ Fin n × Fin n := (Equiv.swap a b).trans q
    let t := (univ : Finset (Fin (n * n))).filter (fun j => d ∣ j.val + 1)
    ∑ i ∈ t, f (q' i) =
      (∑ i ∈ t, f (q i)) +
      (if d ∣ a.val + 1 ∧ ¬ d ∣ b.val + 1 then f (q b) - f (q a) else 0) +
      (if d ∣ b.val + 1 ∧ ¬ d ∣ a.val + 1 then f (q a) - f (q b) else 0) := by
  intro q' t
  have h1 : ∑ i ∈ t, f (q' i) - ∑ i ∈ t, f (q i) = ∑ i ∈ t, (f (q' i) - f (q i)) := by
    rw [Finset.sum_sub_distrib]
  have hzero : ∀ i ∈ t, i ≠ a → i ≠ b → f (q' i) - f (q i) = 0 := by
    intro i _ hia hib
    have hsw : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne hia hib
    simp [q', hsw]
  have hsub : ∑ i ∈ t, (f (q' i) - f (q i)) =
      (if a ∈ t then f (q' a) - f (q a) else 0) +
      (if b ∈ t then f (q' b) - f (q b) else 0) := by
    have h2 : ∑ i ∈ t, (f (q' i) - f (q i)) =
        ∑ i ∈ t ∩ {a, b}, (f (q' i) - f (q i)) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro i hi hnot
      have hne : i ∉ ({a, b} : Finset (Fin (n * n))) := fun hm => hnot (Finset.mem_inter.mpr ⟨hi, hm⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact hzero i hi hne.1 hne.2
    rw [h2]
    have h3 : ∑ i ∈ t ∩ {a, b}, (f (q' i) - f (q i)) =
        ∑ i ∈ ({a, b} : Finset (Fin (n * n))), if i ∈ t then f (q' i) - f (q i) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp [and_comm]
    rw [h3, Finset.sum_pair hab]
  have hqa : q' a = q b := by simp [q']
  have hqb : q' b = q a := by simp [q']
  rw [hqa, hqb] at hsub
  by_cases ha : d ∣ a.val + 1 <;> by_cases hb : d ∣ b.val + 1
  · have hat : a ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hbt : b ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    simp only [hat, hbt, ↓reduceIte] at hsub
    simp only [ha, hb, not_true_eq_false, and_false, ↓reduceIte, add_zero]
    linarith
  · have hat : a ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hbt : b ∉ t := by simp [t, hb]
    simp only [hat, hbt, ↓reduceIte, add_zero] at hsub
    simp only [ha, hb, not_false_eq_true, and_self, ↓reduceIte, false_and, add_zero]
    linarith
  · have hat : a ∉ t := by simp [t, ha]
    have hbt : b ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    simp only [hat, hbt, ↓reduceIte, zero_add] at hsub
    simp only [ha, hb, false_and, ↓reduceIte, not_false_eq_true, and_self, add_zero]
    linarith
  · have hat : a ∉ t := by simp [t, ha]
    have hbt : b ∉ t := by simp [t, hb]
    simp only [hat, hbt, ↓reduceIte, add_zero] at hsub
    simp only [ha, hb, false_and, ↓reduceIte, add_zero]
    linarith

private lemma radial_swap_sub {n : ℕ} (q : Fin (n * n) ≃ Fin n × Fin n)
    (a b : Fin (n * n)) (hab : a ≠ b) :
    let q' : Fin (n * n) ≃ Fin n × Fin n := (Equiv.swap a b).trans q
    (∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q' i)) -
    (∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) =
    ((W (n * n) (a.val + 1) : ℤ) - (W (n * n) (b.val + 1) : ℤ)) *
      (radCoord n (q b) - radCoord n (q a)) := by
  intro q'
  rw [← Finset.sum_sub_distrib]
  have hzero : ∀ i : Fin (n * n), i ∉ ({a, b} : Finset (Fin (n * n))) →
      (W (n * n) (i.val + 1) : ℤ) * radCoord n (q' i) -
      (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i) = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hsw : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
    simp [q', hsw]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin (n * n)))) (fun i _ hi => hzero i hi)]
  rw [Finset.sum_pair hab]
  have hqa : q' a = q b := by simp [q']
  have hqb : q' b = q a := by simp [q']
  rw [hqa, hqb]
  ring

/-- **Theorem 1 (Exact Closed-Form Discrete Gradient / Pairwise Swap Identity, `∀ n`)**:
Swapping the grid positions of labels `a + 1` and `b + 1` changes `4 * val n` by the exact
radial-weight exchange minus the centroid-energy change over divisors separating `a + 1` and `b + 1`. -/
theorem four_val_swap_sub {n : ℕ} (q : Fin (n * n) ≃ Fin n × Fin n)
    (a b : Fin (n * n)) (hab : a ≠ b) :
    let q' : Fin (n * n) ≃ Fin n × Fin n := (Equiv.swap a b).trans q
    let dx : ℤ := cCoord n (q b).1 - cCoord n (q a).1
    let dy : ℤ := cCoord n (q b).2 - cCoord n (q a).2
    4 * (OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) : ℤ) -
    4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) =
      ((W (n * n) (a.val + 1) : ℤ) - (W (n * n) (b.val + 1) : ℤ)) *
        (radCoord n (q b) - radCoord n (q a)) -
      ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ a.val + 1 ∧ ¬ d ∣ b.val + 1),
        (d.totient : ℤ) * ((2 * Sx n q d + dx) * dx + (2 * Sy n q d + dy) * dy) -
      ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ b.val + 1 ∧ ¬ d ∣ a.val + 1),
        (d.totient : ℤ) * ((-2 * Sx n q d + dx) * dx + (-2 * Sy n q d + dy) * dy) := by
  intro q' dx dy
  rw [four_val_eq_radial_sub_centroid n q', four_val_eq_radial_sub_centroid n q]
  have hrad := radial_swap_sub q a b hab
  have hpen :
      (∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q' d ^ 2 + Sy n q' d ^ 2)) -
      (∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q d ^ 2 + Sy n q d ^ 2)) =
      (∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ a.val + 1 ∧ ¬ d ∣ b.val + 1),
        (d.totient : ℤ) * ((2 * Sx n q d + dx) * dx + (2 * Sy n q d + dy) * dy)) +
      (∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ b.val + 1 ∧ ¬ d ∣ a.val + 1),
        (d.totient : ℤ) * ((-2 * Sx n q d + dx) * dx + (-2 * Sy n q d + dy) * dy)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx := sum_swap_filter q a b hab d (fun s => cCoord n s.1)
    have hy := sum_swap_filter q a b hab d (fun s => cCoord n s.2)
    change Sx n q' d = Sx n q d + _ + _ at hx
    change Sy n q' d = Sy n q d + _ + _ at hy
    by_cases ha : d ∣ a.val + 1 <;> by_cases hb : d ∣ b.val + 1
    · simp only [ha, hb, not_true_eq_false, and_false, ↓reduceIte, add_zero] at hx hy ⊢
      rw [hx, hy]; ring
    · simp only [ha, hb, not_false_eq_true, and_self, ↓reduceIte, false_and, add_zero] at hx hy ⊢
      rw [hx, hy]; dsimp only [dx, dy]; ring
    · simp only [ha, hb, false_and, ↓reduceIte, not_false_eq_true, and_self, add_zero] at hx hy ⊢
      rw [hx, hy]; dsimp only [dx, dy]; ring
    · simp only [ha, hb, false_and, ↓reduceIte, add_zero] at hx hy ⊢
      rw [hx, hy]; ring
  change (∑ i, (W (n * n) (i.val + 1) : ℤ) * radCoord n (q' i) -
      ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q' d ^ 2 + Sy n q' d ^ 2)) -
    (∑ i, (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i) -
      ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q d ^ 2 + Sy n q d ^ 2)) = _
  linarith

/-- **Corollary 2 (One-Sided Divisibility Swap Formula, `∀ n`)**:
When `(a + 1) ∣ (b + 1)`, swapping `a + 1` and `b + 1` has ONLY a single divisor sum over
`{d ∈ [1, n²/2] : d ∣ b + 1 ∧ ¬ d ∣ a + 1}`. -/
theorem four_val_swap_of_dvd {n : ℕ} (q : Fin (n * n) ≃ Fin n × Fin n)
    (a b : Fin (n * n)) (hab : a ≠ b) (hdvd : a.val + 1 ∣ b.val + 1) :
    let q' : Fin (n * n) ≃ Fin n × Fin n := (Equiv.swap a b).trans q
    let dx : ℤ := cCoord n (q b).1 - cCoord n (q a).1
    let dy : ℤ := cCoord n (q b).2 - cCoord n (q a).2
    4 * (OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) : ℤ) -
    4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) =
      ((W (n * n) (a.val + 1) : ℤ) - (W (n * n) (b.val + 1) : ℤ)) *
        (radCoord n (q b) - radCoord n (q a)) -
      ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => d ∣ b.val + 1 ∧ ¬ d ∣ a.val + 1),
        (d.totient : ℤ) * ((-2 * Sx n q d + dx) * dx + (-2 * Sy n q d + dy) * dy) := by
  have h := four_val_swap_sub q a b hab
  have hempty : (Icc 1 (n * n / 2)).filter (fun d => d ∣ a.val + 1 ∧ ¬ d ∣ b.val + 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d _ hda
    exact hda.2 (dvd_trans hda.1 hdvd)
  dsimp only at h
  rw [hempty, Finset.sum_empty, sub_zero] at h
  exact h

/-- **Corollary 3 (Zero-Centroid Optimal Swap Inequality, `∀ n`)**:
If every divisor `d ∈ [1, n²/2]` separating `a + 1` and `b + 1` is already balanced (`Sx = Sy = 0`)
and `a + 1` and `b + 1` share the same small divisors, the swap preserves `val n` identically. -/
theorem val_swap_eq_of_same_small_divisors {n : ℕ} (q : Fin (n * n) ≃ Fin n × Fin n)
    (a b : Fin (n * n))
    (hdiv : ∀ d ∈ Icc 1 (n * n / 2), d ∣ a.val + 1 ↔ d ∣ b.val + 1) :
    let q' : Fin (n * n) ≃ Fin n × Fin n := (Equiv.swap a b).trans q
    OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) =
    OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) := by
  intro q'
  by_cases hab : a = b
  · subst hab; simp [q']
  · have h := four_val_swap_sub q a b hab
    have hW : W (n * n) (a.val + 1) = W (n * n) (b.val + 1) := by
      unfold W
      congr 1
      ext d
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hd, h1⟩ => ⟨hd, (hdiv d hd).mp h1⟩, fun ⟨hd, h1⟩ => ⟨hd, (hdiv d hd).mpr h1⟩⟩
    have he1 : (Icc 1 (n * n / 2)).filter (fun d => d ∣ a.val + 1 ∧ ¬ d ∣ b.val + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro d hd h1; exact h1.2 ((hdiv d hd).mp h1.1)
    have he2 : (Icc 1 (n * n / 2)).filter (fun d => d ∣ b.val + 1 ∧ ¬ d ∣ a.val + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro d hd h1; exact h1.2 ((hdiv d hd).mpr h1.1)
    dsimp only at h
    rw [hW, he1, he2, Finset.sum_empty, Finset.sum_empty] at h
    have h4 : (OMA.S_oeis_a261177.val n (fun s => (q'.symm s).val + 1) : ℤ) =
        (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) := by linarith
    exact_mod_cast h4

private lemma odd_sum_sq_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, Odd (f i)) (hs : Odd s.card) :
    1 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have hodd : Odd (∑ i ∈ s, f i) := by
    have hparity : ∀ t : Finset ι, (∀ i ∈ t, Odd (f i)) → Even (∑ i ∈ t, f i - (t.card : ℤ)) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => intro _; simp
      | cons a t ha ih =>
        intro hft
        rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
        obtain ⟨k, hk⟩ := hft a (Finset.mem_cons_self a t)
        obtain ⟨m, hm⟩ := ih (fun i hi => hft i (Finset.mem_cons_of_mem hi))
        exact ⟨k + m, by linarith⟩
    obtain ⟨m, hm⟩ := hparity s hf
    obtain ⟨k, hk⟩ := hs
    have hcard : (s.card : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    exact ⟨m + k, by linarith⟩
  have hne : ∑ i ∈ s, f i ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd; omega
  have h1 : 1 ≤ |∑ i ∈ s, f i| := Int.one_le_abs hne
  nlinarith [sq_abs (∑ i ∈ s, f i)]

/-- **Theorem 4 (Universal Even-`n` Centroid-Parity-Tightened Radial Bound, `∀ n`)**:
For every `n : ℕ` and every grid bijection `q`,
`4 * val n q ≤ ∑ i, W(n², i+1) * radCoord n (q i) - evenParityDeficit n`. -/
theorem four_val_le_radial_sub_even_parity {n : ℕ} (q : Fin (n * n) ≃ Fin n × Fin n) :
    4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) ≤
      (∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i)) -
      evenParityDeficit n := by
  rw [four_val_eq_radial_sub_centroid n q]
  unfold evenParityDeficit
  split_ifs with heven
  · have hpen_ge :
        2 * ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => (n * n / d) % 2 = 1), (d.totient : ℤ) ≤
        ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q d ^ 2 + Sy n q d ^ 2) := by
      rw [Finset.mul_sum]
      calc ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => (n * n / d) % 2 = 1), 2 * (d.totient : ℤ)
          ≤ ∑ d ∈ (Icc 1 (n * n / 2)).filter (fun d => (n * n / d) % 2 = 1),
              (d.totient : ℤ) * (Sx n q d ^ 2 + Sy n q d ^ 2) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rcases Finset.mem_filter.mp hd with ⟨hdIcc, hodd_m⟩
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
            have hcard : (univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1)).card = n * n / d :=
              card_multiples_fin (n * n) d hd1
            have hodd_c : Odd (univ.filter (fun j : Fin (n * n) => d ∣ j.val + 1)).card := by
              rw [hcard]; exact Nat.odd_iff.mpr hodd_m
            have hodd_coord : ∀ k : Fin n, Odd (cCoord n k) := fun k => by
              unfold cCoord; exact Int.odd_iff.mpr (by omega)
            have hx1 : 1 ≤ Sx n q d ^ 2 := odd_sum_sq_ge_one _ (fun i => cCoord n (q i).1) (fun _ _ => hodd_coord _) hodd_c
            have hy1 : 1 ≤ Sy n q d ^ 2 := odd_sum_sq_ge_one _ (fun i => cCoord n (q i).2) (fun _ _ => hodd_coord _) hodd_c
            have hphi_nn : (0 : ℤ) ≤ (d.totient : ℤ) := Nat.cast_nonneg _
            nlinarith
        _ ≤ ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q d ^ 2 + Sy n q d ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => ?_
            exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    change _ - ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q d ^ 2 + Sy n q d ^ 2) ≤ _
    linarith
  · have hpen_nn : (0 : ℤ) ≤ ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q d ^ 2 + Sy n q d ^ 2) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    change _ - ∑ d ∈ Icc 1 (n * n / 2), (d.totient : ℤ) * (Sx n q d ^ 2 + Sy n q d ^ 2) ≤ _
    linarith

private lemma strictMono_perm_eq_refl {m : ℕ} (σ : Equiv.Perm (Fin m))
    (h : StrictMono σ) : σ = Equiv.refl (Fin m) := by
  have hle_any : ∀ (τ : Equiv.Perm (Fin m)), StrictMono τ → ∀ (n : ℕ) (hn : n < m), n ≤ (τ ⟨n, hn⟩).val := by
    intro τ hτ n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (τ ⟨k, hk'⟩).val := ih hk'
      have h2 : (τ ⟨k, hk'⟩).val < (τ ⟨k + 1, hk⟩).val := hτ (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ by change k < k + 1; omega)
      omega
  have hinv : StrictMono σ.symm := fun a b hab => by
    by_contra hle'
    push Not at hle'
    have := h.monotone hle'
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt.mpr this hab
  ext i
  have hle : i.val ≤ (σ i).val := hle_any σ h i.val i.isLt
  have hge : (σ i).val ≤ i.val := by
    have h1 := hle_any σ.symm hinv (σ i).val (σ i).isLt
    have heq : (⟨(σ i).val, (σ i).isLt⟩ : Fin m) = σ i := Fin.eta (σ i) (σ i).isLt
    rw [heq, Equiv.symm_apply_apply] at h1
    exact h1
  exact Nat.le_antisymm hge hle

private lemma rearrangement_fin {m : ℕ} {f g : Fin m → ℤ}
    (hf : Monotone f) (hg : Monotone g) (τ : Equiv.Perm (Fin m)) :
    ∑ k : Fin m, f k * g (τ k) ≤ ∑ k : Fin m, f k * g k := by
  let invSet (σ : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
    (univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)
  suffices ∀ c : ℕ, ∀ σ : Equiv.Perm (Fin m), (invSet σ).card = c →
      ∑ k : Fin m, f k * g (σ k) ≤ ∑ k : Fin m, f k * g k from this (invSet τ).card τ rfl
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro σ hcard
    by_cases hadj : ∃ k : ℕ, ∃ hk : k + 1 < m,
        σ ⟨k + 1, hk⟩ < σ ⟨k, Nat.lt_of_succ_lt hk⟩
    · obtain ⟨k, hk, hlt⟩ := hadj
      let a : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩
      let b : Fin m := ⟨k + 1, hk⟩
      have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      let σ' : Equiv.Perm (Fin m) := (Equiv.swap a b).trans σ
      have hgain : ∑ j : Fin m, f j * g (σ j) ≤ ∑ j : Fin m, f j * g (σ' j) := by
        have hdiff : ∑ j : Fin m, f j * g (σ' j) - ∑ j : Fin m, f j * g (σ j) =
            (f b - f a) * (g (σ a) - g (σ b)) := by
          rw [← Finset.sum_sub_distrib]
          have hzero : ∀ j : Fin m, j ∉ ({a, b} : Finset (Fin m)) →
              f j * g (σ' j) - f j * g (σ j) = 0 := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [σ', Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin m))) (fun j _ hj => hzero j hj)]
          rw [Finset.sum_pair hab]
          have hsa : σ' a = σ b := by simp [σ']
          have hsb : σ' b = σ a := by simp [σ']
          rw [hsa, hsb]; ring
        have hfb : f a ≤ f b := hf (show a ≤ b by change k ≤ k + 1; omega)
        have hga : g (σ b) ≤ g (σ a) := hg (le_of_lt hlt)
        nlinarith
      have hcard_lt : (invSet σ').card < (invSet σ).card := by
        let sw : Fin m × Fin m → Fin m × Fin m := fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2)
        have hsub : (invSet σ').image sw ⊂ invSet σ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            rcases Finset.mem_filter.mp hp with ⟨_, hp12, hsp⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · -- Since a.val + 1 = b.val and p.1 < p.2, either (p.1, p.2) = (a, b) (impossible since σ' b < σ' a fails) or swap preserves <
              by_cases hpa : p.1 = a
              · by_cases hpb : p.2 = b
                · rw [hpa, hpb] at hsp
                  have hsa : σ' a = σ b := by simp [σ']
                  have hsb : σ' b = σ a := by simp [σ']
                  rw [hsa, hsb] at hsp
                  exact absurd (lt_trans hlt hsp) (lt_irrefl _)
                · have hp2_gt : b.val < p.2.val := by
                    have h1 : a.val < p.2.val := hpa ▸ hp12
                    have h2 : p.2.val ≠ b.val := fun heq => hpb (Fin.ext heq)
                    dsimp [a, b] at h1 h2 ⊢; omega
                  have hne2a : p.2 ≠ a := fun h => by rw [hpa, h] at hp12; exact lt_irrefl _ hp12
                  dsimp [sw]
                  rw [hpa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne2a hpb]
                  exact hp2_gt
              · by_cases hpb : p.2 = b
                · have hp1_lt : p.1.val < a.val := by
                    have h1 : p.1.val < b.val := hpb ▸ hp12
                    have h2 : p.1.val ≠ a.val := fun heq => hpa (Fin.ext heq)
                    dsimp [a, b] at h1 h2 ⊢; omega
                  have hne1b : p.1 ≠ b := fun h => by rw [hpb, h] at hp12; exact lt_irrefl _ hp12
                  dsimp [sw]
                  rw [hpb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpa hne1b]
                  exact hp1_lt
                · by_cases hp1b : p.1 = b
                  · have hp2_gt : b.val < p.2.val := hp1b ▸ hp12
                    have hne2a : p.2 ≠ a := fun h => by rw [h] at hp2_gt; dsimp [a, b] at hp2_gt; omega
                    dsimp [sw]
                    rw [hp1b, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne2a hpb]
                    change a.val < p.2.val; dsimp [a, b] at hp2_gt ⊢; omega
                  · by_cases hp2a : p.2 = a
                    · have hp1_lt : p.1.val < a.val := hp2a ▸ hp12
                      dsimp [sw]
                      rw [hp2a, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpa hp1b]
                      change p.1.val < b.val; dsimp [a, b] at hp1_lt ⊢; omega
                    · dsimp [sw]
                      rw [Equiv.swap_apply_of_ne_of_ne hpa hp1b, Equiv.swap_apply_of_ne_of_ne hp2a hpb]
                      exact hp12
            · simpa [sw, σ'] using hsp
          · intro heq
            have hab_mem : (a, b) ∈ invSet σ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, show a.val < b.val by dsimp [a, b]; omega, hlt⟩
            rw [← heq] at hab_mem
            obtain ⟨p, hp, hsw⟩ := Finset.mem_image.mp hab_mem
            have hp1 : p.1 = b := by
              have h1 : Equiv.swap a b p.1 = a := congrArg Prod.fst hsw
              have := congrArg (Equiv.swap a b) h1
              simpa using this
            have hp2 : p.2 = a := by
              have h2 : Equiv.swap a b p.2 = b := congrArg Prod.snd hsw
              have := congrArg (Equiv.swap a b) h2
              simpa using this
            have hp12 : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2.1
            rw [hp1, hp2] at hp12
            dsimp [a, b] at hp12; omega
        have hinj : Set.InjOn sw (invSet σ' : Set (Fin m × Fin m)) := fun x _ y _ hxy => by
          have h1 : Equiv.swap a b x.1 = Equiv.swap a b y.1 := congrArg Prod.fst hxy
          have h2 : Equiv.swap a b x.2 = Equiv.swap a b y.2 := congrArg Prod.snd hxy
          exact Prod.ext ((Equiv.swap a b).injective h1) ((Equiv.swap a b).injective h2)
        have hlt_c := Finset.card_lt_card hsub
        rwa [Finset.card_image_of_injOn hinj] at hlt_c
      have hrec := ih (invSet σ').card (hcard ▸ hcard_lt) σ' rfl
      linarith
    · push Not at hadj
      have hstrict : StrictMono σ := by
        intro i j hij
        have hstep : ∀ d : ℕ, ∀ x : Fin m, (hx : x.val + d < m) →
            d > 0 → σ x < σ ⟨x.val + d, hx⟩ := by
          intro d; induction d with
          | zero => intro _ _ hd0; omega
          | succ d' ihd =>
            intro x hx _
            have hle_last : σ ⟨x.val + d', by omega⟩ ≤ σ ⟨x.val + d' + 1, hx⟩ :=
              hadj (x.val + d') hx
            have hne_last : σ ⟨x.val + d', by omega⟩ ≠ σ ⟨x.val + d' + 1, hx⟩ :=
              fun heq => by
                have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
            have hlt_last : σ ⟨x.val + d', by omega⟩ < σ ⟨x.val + d' + 1, hx⟩ :=
              lt_of_le_of_ne hle_last hne_last
            cases d' with
            | zero => simpa using hlt_last
            | succ d'' => exact lt_trans (ihd x (by omega) (by omega)) hlt_last
        have hdj : j.val - i.val > 0 := by omega
        have h1 := hstep (j.val - i.val) i (by have := j.isLt; omega) hdj
        have hj_eq : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin m) = j := by
          ext; dsimp; omega
        rwa [hj_eq] at h1
      rw [strictMono_perm_eq_refl σ hstrict]
      exact le_rfl

/-- **Theorem 5 (Universal Sorted Rearrangement Bound on `OMA.S_oeis_a261177.a n`, `∀ n`)**:
For any `n : ℕ` and ANY monotone sorting bijections `eW : Fin (n*n) ≃ Fin (n*n)` (sorting `W (n²)`)
and `eR : Fin (n*n) ≃ Fin n × Fin n` (sorting `radCoord n`),
`4 * OMA.S_oeis_a261177.a n ≤ ∑ k, W(n², eW k + 1) * radCoord n (eR k) - evenParityDeficit n`. -/
theorem four_a_le_rearrangement_sub_even_parity {n : ℕ}
    (eW : Fin (n * n) ≃ Fin (n * n))
    (eR : Fin (n * n) ≃ Fin n × Fin n)
    (hW : Monotone (fun k : Fin (n * n) => (W (n * n) ((eW k).val + 1) : ℤ)))
    (hR : Monotone (fun k : Fin (n * n) => radCoord n (eR k))) :
    4 * (OMA.S_oeis_a261177.a n : ℤ) ≤
      (∑ k : Fin (n * n), (W (n * n) ((eW k).val + 1) : ℤ) * radCoord n (eR k)) -
      evenParityDeficit n := by
  have hall : ∀ q : Fin (n * n) ≃ Fin n × Fin n,
      4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) ≤
      (∑ k : Fin (n * n), (W (n * n) ((eW k).val + 1) : ℤ) * radCoord n (eR k)) -
      evenParityDeficit n := by
    intro q
    have h1 := four_val_le_radial_sub_even_parity q
    let τ : Equiv.Perm (Fin (n * n)) := (eW.trans q).trans eR.symm
    have hrearr :
        ∑ k : Fin (n * n), (W (n * n) ((eW k).val + 1) : ℤ) * radCoord n (eR (τ k)) ≤
        ∑ k : Fin (n * n), (W (n * n) ((eW k).val + 1) : ℤ) * radCoord n (eR k) :=
      rearrangement_fin hW hR τ
    have hsum_eq :
        ∑ i : Fin (n * n), (W (n * n) (i.val + 1) : ℤ) * radCoord n (q i) =
        ∑ k : Fin (n * n), (W (n * n) ((eW k).val + 1) : ℤ) * radCoord n (eR (τ k)) := by
      rw [← Equiv.sum_comp eW]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [τ]
    linarith
  unfold OMA.S_oeis_a261177.a
  have hnonempty : (Finset.univ : Finset (Equiv.Perm (Fin n × Fin n))).Nonempty := ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup _ hnonempty
    (fun σ => OMA.S_oeis_a261177.val n (fun p => ((finProdFinEquiv (σ p)) : ℕ) + 1))
  rw [hσ]
  let q : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm.trans σ.symm
  have hfn : (fun p : Fin n × Fin n => ((finProdFinEquiv (σ p)) : ℕ) + 1) =
      (fun s : Fin n × Fin n => (q.symm s).val + 1) := by
    funext s; simp [q]
  rw [hfn]
  exact hall q

end DelacorteExtremal
