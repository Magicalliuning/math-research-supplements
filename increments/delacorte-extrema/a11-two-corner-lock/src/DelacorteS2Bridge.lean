import OMAStatements.S_oeis_a261177
import DelacorteS2Check

/-!
# Exact Parametric Bridge from `DelacorteS2Any` (`scoreLHS n`) to `OMA.S_oeis_a261177.val n`

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Proves `four_val_eq_scoreLHS` for arbitrary side length `n ≥ 1`:
  `4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) =
     DelacorteS2Any.scoreLHS n phiL wL (toBijN n q).f`
whenever `phiL` and `wL` match the canonical totient and multiplicity-weight tables for `n`.

Combined with `DelacorteS2Any.checkS1S2_kill`, any verified pure-`Init` two-stage certificate
directly proves `OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ target`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace DelacorteS2Bridge

open scoped BigOperators
open Finset DelacorteS2Any

private theorem coordinate_var {ι : Type*} (s : Finset ι) (x : ι → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2) =
    2 * ((s.card : ℤ) * (∑ i ∈ s, (x i) ^ 2) - (∑ i ∈ s, x i) ^ 2) := by
  have row (i : ι) :
      (∑ j ∈ s, (x i - x j) ^ 2) =
      (s.card : ℤ) * (x i) ^ 2 - (2 * x i) * (∑ j ∈ s, x j) + ∑ j ∈ s, (x j) ^ 2 := by
    calc
      _ = ∑ j ∈ s, ((x i) ^ 2 - (2 * x i) * x j + (x j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ∑ i ∈ s, ((s.card : ℤ) * (x i) ^ 2 - (2 * x i) * (∑ j ∈ s, x j) + ∑ j ∈ s, (x j) ^ 2) :=
      Finset.sum_congr rfl fun i _ => row i
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring

private theorem plane_var {ι : Type*} (s : Finset ι) (x y : ι → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    2 * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, y i) ^ 2)) := by
  simp only [Finset.sum_add_distrib]
  rw [coordinate_var, coordinate_var]
  ring

private theorem gcd_filtered (a b bound : ℕ) (ha : 0 < a) (hbound : a ≤ bound) :
    Nat.gcd a b = ∑ d ∈ (Finset.range (bound + 1)).filter (fun d => d ∣ a ∧ d ∣ b),
      Nat.totient d := by
  have h : (Nat.gcd a b).divisors =
      (Finset.range (bound + 1)).filter (fun d => d ∣ a ∧ d ∣ b) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hda, hdb⟩, _⟩
      exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd ha hda).trans hbound), hda, hdb⟩
    · rintro ⟨_, hda, hdb⟩
      exact ⟨⟨hda, hdb⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left b ha)⟩
  rw [← h, Nat.sum_totient]

private theorem divisor_variance {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (label : ι → ℕ) (x y : ι → ℤ) (bound : ℕ)
    (hlabel : ∀ i ∈ s, 0 < label i ∧ label i ≤ bound) :
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (label i) (label j) : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    ∑ d ∈ Finset.range (bound + 1),
      let t := s.filter (fun i => d ∣ label i)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
  have hstep1 :
      (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (label i) (label j) : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Finset.range (bound + 1),
        (if d ∣ label i ∧ d ∣ label j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hli := hlabel i hi
    have hgcd : (Nat.gcd (label i) (label j) : ℤ) =
        ∑ d ∈ (Finset.range (bound + 1)).filter (fun d => d ∣ label i ∧ d ∣ label j), (d.totient : ℤ) := by
      rw [gcd_filtered (label i) (label j) bound hli.1 hli.2, Nat.cast_sum]
    rw [hgcd, Finset.sum_mul, Finset.sum_filter]
  rw [hstep1]
  have hswap1 :
      (∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Finset.range (bound + 1),
        (if d ∣ label i ∧ d ∣ label j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0)) =
      ∑ d ∈ Finset.range (bound + 1), ∑ i ∈ s, ∑ j ∈ s,
        (if d ∣ label i ∧ d ∣ label j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0) := by
    calc
      _ = ∑ i ∈ s, ∑ d ∈ Finset.range (bound + 1), ∑ j ∈ s,
            (if d ∣ label i ∧ d ∣ label j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hfilt :
      (∑ i ∈ s, ∑ j ∈ s,
        (if d ∣ label i ∧ d ∣ label j then (d.totient : ℤ) * ((x i - x j) ^ 2 + (y i - y j) ^ 2) else 0)) =
      (d.totient : ℤ) * (∑ i ∈ s.filter (fun i => d ∣ label i),
        ∑ j ∈ s.filter (fun j => d ∣ label j), ((x i - x j) ^ 2 + (y i - y j) ^ 2)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hdi : d ∣ label i
    · rw [if_pos hdi, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by by_cases hdj : d ∣ label j <;> simp [hdi, hdj]
    · rw [if_neg hdi]
      exact Finset.sum_eq_zero fun j _ => by simp [hdi]
  rw [hfilt, plane_var]

private theorem short_moment {ι : Type*} (t : Finset ι) (x y : ι → ℤ) (hcard : t.card ≤ 1) :
    (t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]; simp
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩; simp

private theorem card_multiples_fin (M d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun i : Fin M => d ∣ i.val + 1)).card = M / d := by
  have hbij : (Finset.univ.filter (fun i : Fin M => d ∣ i.val + 1)).card =
      (Finset.Icc 1 (M / d)).card := by
    refine Finset.card_bij (fun i _ => (i.val + 1) / d) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Icc]
      refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hi) hd,
              Nat.div_le_div_right (by omega)⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 := Nat.div_mul_cancel hi₁
      have h2 := Nat.div_mul_cancel hi₂
      rw [heq] at h1
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkd_pos : 1 ≤ k * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hkd_le : k * d ≤ M := by
        calc k * d ≤ (M / d) * d := Nat.mul_le_mul_right d hk.2
        _ ≤ M := Nat.div_mul_le_self M d
      refine ⟨⟨k * d - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : k * d - 1 + 1 = k * d := Nat.sub_add_cancel hkd_pos
        rw [this]; exact dvd_mul_left d k
      · have : k * d - 1 + 1 = k * d := Nat.sub_add_cancel hkd_pos
        rw [this]; exact Nat.mul_div_cancel k hd
  rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (M / d) 1

private theorem even_raw {α : Type*} [Fintype α] (F : α → α → ℕ)
    (hsym : ∀ a b, F a b = F b a) (hdiag : ∀ a, F a a = 0) :
    Even (∑ a : α, ∑ b : α, F a b) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let G (i j : Fin (Fintype.card α)) : ℕ := F (e.symm i) (e.symm j)
  have hsum : (∑ a : α, ∑ b : α, F a b) = ∑ i, ∑ j, G i j := by
    rw [← Equiv.sum_comp e.symm (fun a => ∑ b : α, F a b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Equiv.sum_comp e.symm (fun b => F (e.symm i) b)).symm
  rw [hsum]
  let S_lt := ∑ i : Fin (Fintype.card α), ∑ j ∈ Finset.univ.filter (fun j => i < j), G i j
  let S_gt := ∑ i : Fin (Fintype.card α), ∑ j ∈ Finset.univ.filter (fun j => j < i), G i j
  have hsplit : (∑ i : Fin (Fintype.card α), ∑ j : Fin (Fintype.card α), G i j) = S_lt + S_gt := by
    have hrow (i : Fin (Fintype.card α)) :
        (∑ j : Fin (Fintype.card α), G i j) =
        (∑ j ∈ Finset.univ.filter (fun j => i < j), G i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), G i j) := by
      have h1 : (∑ j : Fin (Fintype.card α), G i j) =
          (∑ j : Fin (Fintype.card α), if i < j then G i j else 0) +
          (∑ j : Fin (Fintype.card α), if j < i then G i j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt)]
        · simp [G, hdiag]
        · simp [hgt, not_lt.mpr (le_of_lt hgt)]
      rw [h1, Finset.sum_filter, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib]
  have heq : S_gt = S_lt := by
    dsimp only [S_gt, S_lt]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [h, G, hsym]
    · simp [h]
  rw [hsplit, heq]
  exact ⟨S_lt, rfl⟩

private theorem sumFN_eq_fin_sum {m : ℕ} (f : ℕ → ℤ) :
    sumFN f (List.range m) = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp [sumFN]
  | succ k ih =>
    rw [List.range_succ, sumFN_append, ih, Fin.sum_univ_castSucc]
    simp [sumFN]

private theorem sumFN_filter_eq_finset {m : ℕ} (p : ℕ → Bool) (f : ℕ → ℤ) :
    sumFN f ((List.range m).filter p) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => p i.val = true), f i.val := by
  induction m with
  | zero => simp [sumFN]
  | succ k ih =>
    rw [List.range_succ, List.filter_append, sumFN_append, ih]
    have hsplit :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => p i.val = true), f i.val) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => p i.val = true), f i.val) +
        (if p k = true then f k else 0) := by
      simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [hsplit]
    cases hp : p k <;> simp [List.filter, hp, sumFN]

/-- Convert a Mathlib bijection `Fin (n*n) ≃ Fin n × Fin n` into a pure-Init `BijN n`. -/
def toBijN (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) : BijN n where
  f i := if h : i < n * n then n * (q ⟨i, h⟩).1.val + (q ⟨i, h⟩).2.val else 0
  inv s := if h : s < n * n then
      (q.symm (⟨s / n, (Nat.div_lt_iff_lt_mul (by
          rcases Nat.eq_zero_or_pos n with rfl | hp
          · simp at h
          · exact hp)).mpr h⟩,
        ⟨s % n, Nat.mod_lt s (by
          rcases Nat.eq_zero_or_pos n with rfl | hp
          · simp at h
          · exact hp)⟩)).val
    else 0
  flt i hi := by
    simp only [hi, ↓reduceDIte]
    have h1 := (q ⟨i, hi⟩).1.isLt
    have h2 := (q ⟨i, hi⟩).2.isLt
    have hmul : n * (q ⟨i, hi⟩).1.val + n ≤ n * n := by
      calc n * (q ⟨i, hi⟩).1.val + n = n * ((q ⟨i, hi⟩).1.val + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n h1
    omega
  invlt s hs := by
    simp only [hs, ↓reduceDIte]
    exact (q.symm _).isLt
  li i hi := by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at hi
      · exact hp
    have h1 := (q ⟨i, hi⟩).1.isLt
    have h2 := (q ⟨i, hi⟩).2.isLt
    have hlt : n * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val < n * n := by
      have hmul : n * (q ⟨i, hi⟩).1.val + n ≤ n * n := by
        calc n * (q ⟨i, hi⟩).1.val + n = n * ((q ⟨i, hi⟩).1.val + 1) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left n h1
      omega
    have hdiv : (n * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val) / n = (q ⟨i, hi⟩).1.val := by
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt h2, add_zero]
    have hmod : (n * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val) % n = (q ⟨i, hi⟩).2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    simp only [hi, hlt, ↓reduceDIte]
    have hpair :
        ((⟨(n * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val) / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩,
          ⟨(n * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val) % n, Nat.mod_lt _ hn⟩) : Fin n × Fin n) = q ⟨i, hi⟩ :=
      Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    rw [hpair, q.symm_apply_apply]
  ri s hs := by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at hs
      · exact hp
    let p : Fin n × Fin n := (⟨s / n, (Nat.div_lt_iff_lt_mul hn).mpr hs⟩, ⟨s % n, Nat.mod_lt s hn⟩)
    rw [dif_pos hs]
    have hlt : (q.symm p).val < n * n := (q.symm p).isLt
    rw [dif_pos hlt]
    have hq : q ⟨(q.symm p).val, hlt⟩ = p := by
      have : (⟨(q.symm p).val, hlt⟩ : Fin (n * n)) = q.symm p := Fin.ext rfl
      rw [this, q.apply_symm_apply]
    rw [hq]
    exact Nat.div_add_mod s n

theorem toBijN_apply (n : ℕ) (q : Fin (n * n) ≃ Fin n × Fin n) (i : Fin (n * n)) :
    (toBijN n q).f i.val = n * (q i).1.val + (q i).2.val := by
  simp [toBijN, i.isLt]

/-- Exact bridge for arbitrary `n ≥ 1` between `OMA.S_oeis_a261177.val n` and `DelacorteS2Any.scoreLHS n`. -/
theorem four_val_eq_scoreLHS (n : ℕ) (hn : 1 ≤ n) (phiL wL : List ℤ)
    (hphi : ∀ d : Fin (n * n / 2 + 1), nthD phiL d.val 0 = (Nat.totient d.val : ℤ))
    (hw : ∀ i : Fin (n * n), nthD wL i.val 0 =
      ∑ d ∈ Finset.range (n * n / 2 + 1),
        if 1 < (n * n) / d ∧ d ∣ i.val + 1 then (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) else 0)
    (q : Fin (n * n) ≃ Fin n × Fin n) :
    4 * (OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) : ℤ) =
    scoreLHS n phiL wL (toBijN n q).f := by
  have hn0 : 0 < n := by omega
  let b := toBijN n q
  have hx : ∀ i : Fin (n * n), coord n (b.f i.val / n) = 2 * ((q i).1.val : ℤ) - ((n : ℤ) - 1) := by
    intro i; unfold coord
    have h := toBijN_apply n q i
    have h2 := (q i).2.isLt
    have hdiv : b.f i.val / n = (q i).1.val := by
      rw [h, Nat.mul_add_div hn0, Nat.div_eq_of_lt h2, add_zero]
    rw [hdiv]
  have hy : ∀ i : Fin (n * n), coord n (b.f i.val % n) = 2 * ((q i).2.val : ℤ) - ((n : ℤ) - 1) := by
    intro i; unfold coord
    have h := toBijN_apply n q i
    have h2 := (q i).2.isLt
    have hmod : b.f i.val % n = (q i).2.val := by
      rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    rw [hmod]
  let x (i : Fin (n * n)) : ℤ := coord n (b.f i.val / n)
  let y (i : Fin (n * n)) : ℤ := coord n (b.f i.val % n)
  let D (s t : Fin n × Fin n) : ℕ :=
    ((((s.1.val : ℤ) - t.1.val) ^ 2 + ((s.2.val : ℤ) - t.2.val) ^ 2)).toNat
  let raw : ℕ := ∑ s : Fin n × Fin n, ∑ t : Fin n × Fin n,
    Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) * D s t
  have hval : OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) = raw / 2 := rfl
  have hraw :
      (∑ i : Fin (n * n), ∑ j : Fin (n * n), (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) *
        ((x i - x j) ^ 2 + (y i - y j) ^ 2)) = 4 * (raw : ℤ) := by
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
      simp only [x, y, hx, hy, D]
      rw [Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      ring
    rw [hd]; ring
  have hdiv := divisor_variance Finset.univ (fun i : Fin (n * n) => i.val + 1) x y (n * n)
    (fun i _ => ⟨by omega, by have := i.isLt; omega⟩)
  have hsplit : (∑ d ∈ Finset.range (n * n + 1),
      let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
      2 * scoreLHS n phiL wL b.f := by
    have hzero : ∀ d ∈ Finset.range (n * n + 1), d ∉ Finset.range (n * n / 2 + 1) →
        let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
        (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
          ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) = 0 := by
      intro d hd hgt
      simp only [Finset.mem_range] at hd hgt
      have hcard : (univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)).card ≤ 1 := by
        rw [card_multiples_fin (n * n) d (by omega)]
        have : (n * n) / d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        omega
      dsimp only
      rw [short_moment _ x y hcard]; ring
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n * n / 2 + 1 ≤ n * n + 1)) hzero]
    have hterm : ∀ d ∈ Finset.range (n * n / 2 + 1),
        (let t := univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)
         (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
           ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
        2 * ((∑ i : Fin (n * n), (if 1 < (n * n) / d ∧ d ∣ i.val + 1 then
            (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) else 0) * radCell n (b.f i.val)) -
          penaltyN n phiL b.f d) := by
      intro d hd
      have hdlt : d < n * n / 2 + 1 := Finset.mem_range.mp hd
      by_cases hd0 : d = 0
      · subst hd0
        simp [penaltyN]
      · have hpos : 0 < d := Nat.pos_of_ne_zero hd0
        have hcard : (univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1)).card = (n * n) / d :=
          card_multiples_fin (n * n) d hpos
        have hmany : 1 < (n * n) / d := by
          have h2le : 2 ≤ (n * n) / d := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          omega
        have hrad : ∀ i : Fin (n * n), (x i) ^ 2 + (y i) ^ 2 = radCell n (b.f i.val) := by
          intro i; simp only [x, y, radCell, sq]
        have hsumR : (d.totient : ℤ) * (((n * n / d : ℕ) : ℤ) *
            ∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), ((x i) ^ 2 + (y i) ^ 2)) =
            ∑ i : Fin (n * n), (if 1 < (n * n) / d ∧ d ∣ i.val + 1 then
              (d.totient : ℤ) * ((n * n / d : ℕ) : ℤ) else 0) * radCell n (b.f i.val) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hdi : d ∣ i.val + 1
          · simp only [hdi, hmany, and_self, ↓reduceIte, hrad i]; ring
          · simp [hdi]
        have hsx : sumFN (fun i => coord n (b.f i / n)) (groupList n d) =
            ∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), x i := by
          unfold groupList
          rw [sumFN_filter_eq_finset]
          refine Finset.sum_congr ?_ fun i _ => rfl
          ext i; simp [Nat.dvd_iff_mod_eq_zero]
        have hsy : sumFN (fun i => coord n (b.f i % n)) (groupList n d) =
            ∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), y i := by
          unfold groupList
          rw [sumFN_filter_eq_finset]
          refine Finset.sum_congr ?_ fun i _ => rfl
          ext i; simp [Nat.dvd_iff_mod_eq_zero]
        have hpen : penaltyN n phiL b.f d =
            (d.totient : ℤ) * ((∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), x i) ^ 2 +
              (∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), y i) ^ 2) := by
          unfold penaltyN
          rw [if_pos hmany, hsx, hsy, hphi ⟨d, hdlt⟩]
          ring
        dsimp only
        rw [hcard, hpen]
        calc
          (d.totient : ℤ) * (2 * (((n * n / d : ℕ) : ℤ) *
              (∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), ((x i) ^ 2 + (y i) ^ 2)) -
              ((∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), x i) ^ 2 +
               (∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), y i) ^ 2)))
            = 2 * ((d.totient : ℤ) * (((n * n / d : ℕ) : ℤ) *
                (∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), ((x i) ^ 2 + (y i) ^ 2))) -
                (d.totient : ℤ) * ((∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), x i) ^ 2 +
                 (∑ i ∈ univ.filter (fun i : Fin (n * n) => d ∣ i.val + 1), y i) ^ 2)) := by ring
          _ = _ := by rw [hsumR]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    unfold scoreLHS
    rw [sumFN_eq_fin_sum, sumFN_eq_fin_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hw i]
    · exact (Fin.sum_univ_eq_sum_range (fun d => penaltyN n phiL b.f d) (n * n / 2 + 1)).symm
  have heven : Even raw := even_raw
    (fun s t => Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) * D s t)
    (fun s t => by
      dsimp only [D]
      have hgcd : Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) =
          Nat.gcd ((q.symm t).val + 1) ((q.symm s).val + 1) := Nat.gcd_comm _ _
      have hd : (((s.1.val : ℤ) - t.1.val) ^ 2 + ((s.2.val : ℤ) - t.2.val) ^ 2) =
          (((t.1.val : ℤ) - s.1.val) ^ 2 + ((t.2.val : ℤ) - s.2.val) ^ 2) := by ring
      rw [hgcd, hd])
    (fun s => by simp [D])
  rcases heven with ⟨k, hk⟩
  have hdiv2 : raw / 2 = k := by omega
  rw [hval, hdiv2]
  have h4 : 4 * (raw : ℤ) = 2 * scoreLHS n phiL wL b.f := by
    rw [← hraw, hdiv, hsplit]
  have hrawk : (raw : ℤ) = 2 * (k : ℤ) := by omega
  linarith

end DelacorteS2Bridge
