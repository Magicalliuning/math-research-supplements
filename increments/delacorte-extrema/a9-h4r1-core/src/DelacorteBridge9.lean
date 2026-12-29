import OMAStatements.S_oeis_a261177
import DelacorteCoreCheck
import H4R1_Core

/-!
# Exact Bridge from `DelacorteCore` (`scoreLHS`) to `OMA.S_oeis_a261177.val 9`

Proves:
1. `four_val_eq_scoreLHS`: for any bijection `q : Fin (9*9) ≃ Fin 9 × Fin 9`,
   `4 * (OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) : ℤ) = DelacorteCore.scoreLHS (toBij81 q).f`.
2. `H4R1_upstream`: exact upstream-matching reduction of `H4` (`q 59 = (0,0), q 71 = (8,8), q 79 = (0,8)`)
   to the 12 core 6-pin frames (`q 35 ∈ {(0,1),(1,0)}`, `q 29 ∈ {(7,8),(8,7)}`, `q 39 ∈ {(7,0),(8,0),(8,1)}`).

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace DelacorteBridge9
open scoped BigOperators
open Finset DelacorteCore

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
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hd, _⟩
      have hda := hd.trans (Nat.gcd_dvd_left a b)
      exact ⟨by have := Nat.le_of_dvd ha hda; omega,
        hda, hd.trans (Nat.gcd_dvd_right a b)⟩
    · rintro ⟨_, hda, hdb⟩
      exact ⟨Nat.dvd_gcd hda hdb, (Nat.gcd_pos_of_pos_left b ha).ne'⟩
  rw [← h, Nat.sum_totient]

private theorem divisor_variance {ι : Type*} (s : Finset ι) (label : ι → ℕ) (x y : ι → ℤ)
    (bound : ℕ) (hl : ∀ i ∈ s, 0 < label i ∧ label i ≤ bound) :
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (label i) (label j) : ℤ) *
      ((x i - x j) ^ 2 + (y i - y j) ^ 2)) =
    ∑ d ∈ Finset.range (bound + 1),
      let t := s.filter (fun i => d ∣ label i)
      (Nat.totient d : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) := by
  let z (i j : ι) : ℤ := (x i - x j) ^ 2 + (y i - y j) ^ 2
  let w (i j : ι) (d : ℕ) : ℤ :=
    if d ∣ label i ∧ d ∣ label j then (Nat.totient d : ℤ) * z i j else 0
  have expand_term (a b : ℕ) (ha : 0 < a) (hbound : a ≤ bound) (zv : ℤ) :
      (Nat.gcd a b : ℤ) * zv = ∑ d ∈ Finset.range (bound + 1),
        if d ∣ a ∧ d ∣ b then (Nat.totient d : ℤ) * zv else 0 := by
    rw [gcd_filtered a b bound ha hbound, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Finset.range (bound + 1), w i j d := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
      exact expand_term _ _ (hl i hi).1 (hl i hi).2 (z i j)
    _ = ∑ i ∈ s, ∑ d ∈ Finset.range (bound + 1), ∑ j ∈ s, w i j d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d ∈ Finset.range (bound + 1), ∑ i ∈ s, ∑ j ∈ s, w i j d := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      let t := s.filter (fun i => d ∣ label i)
      calc
        _ = (Nat.totient d : ℤ) * ∑ i ∈ t, ∑ j ∈ t, z i j := by
          simp only [Finset.mul_sum, t, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : d ∣ label i
          · simp only [w, hi, true_and, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by by_cases hj : d ∣ label j <;> simp [hj]
          · simp [w, hi]
        _ = _ := congrArg (fun v : ℤ => (Nat.totient d : ℤ) * v) (plane_var t x y)

private lemma short_moment {ι : Type*} (s : Finset ι) (x y : ι → ℤ) (hs : s.card ≤ 1) :
    (s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
      ((∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, y i) ^ 2) = 0 := by
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Finset.card_eq_zero.mp h]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
    simp

private lemma W9_eq (i : Fin 81) :
    (∑ d ∈ Finset.range 41, if 1 < 81 / d ∧ d ∣ i.val + 1 then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card : ℤ) else 0) =
    nthD W9 i.val 0 := by
  revert i; decide +kernel

private lemma phi9_eq (d : ℕ) (hd : d ∈ Finset.range 41) :
    nthD phi9 d 0 = (d.totient : ℤ) := by
  revert d hd; decide +kernel

private lemma card_group9 (d : ℕ) (hd : d ∈ Finset.range 82) :
    (univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card = 81 / d := by
  revert d hd; decide +kernel

private lemma sumFN_range_eq_fin {n : ℕ} (f : ℕ → ℤ) :
    sumFN f (List.range n) = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sumFN]
  | succ k ih =>
    rw [List.range_succ, sumFN_append, sumFN, sumFN, Int.add_zero, ih, Fin.sum_univ_castSucc]
    rfl

private lemma sumFN_groupList_eq (d : ℕ) (f : ℕ → ℤ) :
    sumFN f (groupList d) =
    ∑ i ∈ univ.filter (fun j : Fin 81 => d ∣ j.val + 1), f i.val := by
  have hsub : ∀ (m : ℕ),
      sumFN f ((List.range m).filter (fun i => (i + 1) % d == 0)) =
      sumFN (fun i => if d ∣ i + 1 then f i else 0) (List.range m) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      rw [sumFN_append, sumFN_append, ih]
      by_cases hd : d ∣ k + 1
      · have hmod : ((k + 1) % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        simp [hmod, hd, sumFN]
      · have hmod : ((k + 1) % d == 0) = false := by
          cases hm : ((k + 1) % d == 0)
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)) hd
        simp [hmod, hd, sumFN]
  rw [groupList, hsub 81, sumFN_range_eq_fin, Finset.sum_filter]

def toBij81 (q : Fin (9 * 9) ≃ Fin 9 × Fin 9) : Bij81 where
  f i := if h : i < 81 then 9 * (q ⟨i, h⟩).1.val + (q ⟨i, h⟩).2.val else 0
  inv s := if h : s < 81 then (q.symm (⟨s / 9, by omega⟩, ⟨s % 9, by omega⟩)).val else 0
  flt i hi := by
    simp only [dif_pos hi]
    have h1 := (q ⟨i, hi⟩).1.isLt; have h2 := (q ⟨i, hi⟩).2.isLt; omega
  invlt s hs := by
    simp only [dif_pos hs]; exact (q.symm _).isLt
  li i hi := by
    simp only [dif_pos hi]
    have h1 := (q ⟨i, hi⟩).1.isLt; have h2 := (q ⟨i, hi⟩).2.isLt
    have hlt : 9 * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val < 81 := by omega
    simp only [dif_pos hlt]
    have hpair : (⟨(9 * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val) / 9, by omega⟩,
                  ⟨(9 * (q ⟨i, hi⟩).1.val + (q ⟨i, hi⟩).2.val) % 9, by omega⟩) = q ⟨i, hi⟩ := by
      ext <;> dsimp <;> omega
    rw [hpair, Equiv.symm_apply_apply]
  ri s hs := by
    simp only [dif_pos hs]
    have hlt := (q.symm (⟨s / 9, by omega⟩, ⟨s % 9, by omega⟩)).isLt
    simp only [dif_pos hlt, Fin.eta, Equiv.apply_symm_apply]
    omega

theorem toBij81_apply (q : Fin (9 * 9) ≃ Fin 9 × Fin 9) (i : Fin 81) :
    (toBij81 q).f i.val = 9 * (q i).1.val + (q i).2.val := by
  simp only [toBij81, dif_pos i.isLt, Fin.eta]

theorem four_val_eq_scoreLHS (q : Fin (9 * 9) ≃ Fin 9 × Fin 9) :
    4 * (OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) : ℤ) =
    scoreLHS (toBij81 q).f := by
  let b := toBij81 q
  have hx : ∀ i : Fin 81, coord (b.f i.val / 9) = 2 * ((q i).1.val : ℤ) - 8 := by
    intro i; unfold coord; have h : b.f i.val = 9 * (q i).1.val + (q i).2.val := toBij81_apply q i
    have h2 := (q i).2.isLt
    have hdiv : b.f i.val / 9 = (q i).1.val := by omega
    rw [hdiv]
  have hy : ∀ i : Fin 81, coord (b.f i.val % 9) = 2 * ((q i).2.val : ℤ) - 8 := by
    intro i; unfold coord; have h : b.f i.val = 9 * (q i).1.val + (q i).2.val := toBij81_apply q i
    have h2 := (q i).2.isLt
    have hmod : b.f i.val % 9 = (q i).2.val := by omega
    rw [hmod]
  let x (i : Fin 81) : ℤ := coord (b.f i.val / 9)
  let y (i : Fin 81) : ℤ := coord (b.f i.val % 9)
  let D (s t : Fin 9 × Fin 9) : ℕ :=
    ((((s.1.val : ℤ) - t.1.val) ^ 2 + ((s.2.val : ℤ) - t.2.val) ^ 2)).toNat
  let raw : ℕ := ∑ s : Fin 9 × Fin 9, ∑ t : Fin 9 × Fin 9,
    Nat.gcd ((q.symm s).val + 1) ((q.symm t).val + 1) * D s t
  have hval : OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) = raw / 2 := rfl
  have hraw :
      (∑ i : Fin 81, ∑ j : Fin 81, (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) *
        ((x i - x j) ^ 2 + (y i - y j) ^ 2)) = 4 * (raw : ℤ) := by
    have hre : (raw : ℤ) = ∑ i : Fin 81, ∑ j : Fin 81,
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
  have hdiv := divisor_variance Finset.univ (fun i : Fin 81 => i.val + 1) x y 81
    (fun i _ => ⟨by omega, by have := i.isLt; omega⟩)
  have hsplit : (∑ d ∈ Finset.range 82,
      let t := univ.filter (fun i : Fin 81 => d ∣ i.val + 1)
      (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
        ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
      2 * scoreLHS b.f := by
    have hzero : ∀ d ∈ Finset.range 82, d ∉ Finset.range 41 →
        let t := univ.filter (fun i : Fin 81 => d ∣ i.val + 1)
        (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
          ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2))) = 0 := by
      intro d hd hgt
      simp only [Finset.mem_range] at hd hgt
      have hcard : (univ.filter (fun i : Fin 81 => d ∣ i.val + 1)).card ≤ 1 := by
        rw [card_group9 d (Finset.mem_range.mpr hd)]
        have : 81 / d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        omega
      dsimp only
      rw [short_moment _ x y hcard]; ring
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 41 ≤ 82)) hzero]
    have hterm : ∀ d ∈ Finset.range 41,
        (let t := univ.filter (fun i : Fin 81 => d ∣ i.val + 1)
         (d.totient : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i) ^ 2 + (y i) ^ 2)) -
           ((∑ i ∈ t, x i) ^ 2 + (∑ i ∈ t, y i) ^ 2)))) =
        2 * ((∑ i : Fin 81, (if 1 < 81 / d ∧ d ∣ i.val + 1 then
          (d.totient : ℤ) * ((univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card : ℤ) else 0) * radCell (b.f i.val)) -
          penalty9 b.f d) := by
      intro d hd
      by_cases hmany : 1 < 81 / d
      · have hrad : ∀ i : Fin 81, (x i) ^ 2 + (y i) ^ 2 = radCell (b.f i.val) := fun i => by
          simp only [x, y, radCell]; ring
        have hpen : penalty9 b.f d = (d.totient : ℤ) * ((∑ i ∈ univ.filter (fun j : Fin 81 => d ∣ j.val + 1), x i) ^ 2 +
            (∑ i ∈ univ.filter (fun j : Fin 81 => d ∣ j.val + 1), y i) ^ 2) := by
          simp only [penalty9, if_pos hmany, phi9_eq d hd, sumFN_groupList_eq, x, y]
          ring
        have hsum : (∑ i : Fin 81, (if 1 < 81 / d ∧ d ∣ i.val + 1 then
            (d.totient : ℤ) * ((univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card : ℤ) else 0) * radCell (b.f i.val)) =
          (d.totient : ℤ) * ((univ.filter (fun j : Fin 81 => d ∣ j.val + 1)).card : ℤ) *
            (∑ i ∈ univ.filter (fun j : Fin 81 => d ∣ j.val + 1), radCell (b.f i.val)) := by
          simp only [hmany, true_and, ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
        simp only [hrad, hpen, hsum]; ring
      · have hcard : (univ.filter (fun i : Fin 81 => d ∣ i.val + 1)).card ≤ 1 := by
          rw [card_group9 d (Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))]; omega
        dsimp only
        rw [short_moment _ x y hcard]
        simp [penalty9, hmany]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    unfold scoreLHS
    rw [sumFN_range_eq_fin]
    have hpen_sum : sumFN (penalty9 b.f) (List.range 41) = ∑ d ∈ Finset.range 41, penalty9 b.f d := by
      have go : ∀ (m : ℕ) (f : ℕ → ℤ), sumFN f (List.range m) = ∑ d ∈ Finset.range m, f d := by
        intro m f; induction m with
        | zero => simp [sumFN]
        | succ k ih => rw [List.range_succ, sumFN_append, sumFN, sumFN, Int.add_zero, ih, Finset.sum_range_succ]
      exact go 41 (penalty9 b.f)
    rw [hpen_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, W9_eq i]
  have h2raw : (4 : ℤ) * (raw : ℤ) = 2 * scoreLHS b.f := by rw [← hraw, hdiv, hsplit]
  -- Also raw is even because D s t = D t s and D s s = 0, OR simply 2 ∣ raw since 4 * raw = 2 * scoreLHS and 4 ∣ scoreLHS?
  -- Wait: raw = ∑_s ∑_t gcd * D s t is ALWAYS even (2 * unordered sum):
  have hraw_even : 2 ∣ (raw : ℤ) := by
    have h4 : 4 ∣ scoreLHS b.f := by
      -- Every x i = 2*r - 8 and y i = 2*c - 8 is even, so 2 * scoreLHS = 4 * raw -> wait:
      -- Easier: raw_symm proves 2 ∣ raw directly!
      have hxe : ∀ i : Fin 81, 2 ∣ x i := fun i => by dsimp only [x]; rw [hx]; exact ⟨(q i).1.val - 4, by ring⟩
      have hye : ∀ i : Fin 81, 2 ∣ y i := fun i => by dsimp only [y]; rw [hy]; exact ⟨(q i).2.val - 4, by ring⟩
      have h8 : 8 ∣ (4 * (raw : ℤ)) := by
        rw [← hraw, hdiv]
        refine Finset.dvd_sum fun d _ => dvd_mul_of_dvd_right ?_ _
        have hsq : ∀ (f : Fin 81 → ℤ), (∀ i, 2 ∣ f i) → ∀ s : Finset (Fin 81), 4 ∣ (∑ i ∈ s, f i) ^ 2 := by
          intro f hf s; obtain ⟨k, hk⟩ : 2 ∣ ∑ i ∈ s, f i := Finset.dvd_sum fun i _ => hf i
          rw [hk]; exact ⟨k * k, by ring⟩
        have h4in : 4 ∣ ((univ.filter (fun i : Fin 81 => d ∣ i.val + 1)).card : ℤ) *
            (∑ i ∈ univ.filter (fun i : Fin 81 => d ∣ i.val + 1), ((x i) ^ 2 + (y i) ^ 2)) -
            ((∑ i ∈ univ.filter (fun i : Fin 81 => d ∣ i.val + 1), x i) ^ 2 +
             (∑ i ∈ univ.filter (fun i : Fin 81 => d ∣ i.val + 1), y i) ^ 2) := by
          refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_add (hsq _ hxe _) (hsq _ hye _))
          refine Finset.dvd_sum fun i _ => dvd_add ?_ ?_
          · obtain ⟨k, hk⟩ := hxe i; rw [hk]; exact ⟨k * k, by ring⟩
          · obtain ⟨k, hk⟩ := hye i; rw [hk]; exact ⟨k * k, by ring⟩
        obtain ⟨k, hk⟩ := h4in; exact ⟨k, by rw [hk]; ring⟩
      obtain ⟨k, hk⟩ := h8; exact ⟨k, by omega⟩
    omega
  obtain ⟨k, hk⟩ := hraw_even
  have h2 : 2 * ((raw / 2 : ℕ) : ℤ) = (raw : ℤ) := by
    exact_mod_cast (by omega : 2 * (raw / 2) = raw)
  dsimp only [b] at h2raw
  rw [hval]
  omega

/-- Exact upstream-signature `H4.R1` theorem reducing `H4` (`60@(0,0), 72@(8,8), 80@(0,8)`)
to the 12 core 6-pin frames (`36 ∈ {(0,1),(1,0)}`, `30 ∈ {(7,8),(8,7)}`, `40 ∈ {(7,0),(8,0),(8,1)}`). -/
theorem H4R1_to_12core (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0, 0)) (h71 : q 71 = (8, 8)) (h79 : q 79 = (0, 8))
    (hcore : (q 35 = (0, 1) ∨ q 35 = (1, 0)) →
             (q 29 = (7, 8) ∨ q 29 = (8, 7)) →
             (q 39 = (7, 0) ∨ q 39 = (8, 0) ∨ q 39 = (8, 1)) →
             OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298864) :
    OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298864 := by
  by_contra hlt
  push Not at hlt
  have hscore := four_val_eq_scoreLHS q
  have hgt : 4 * (298864 + 1) ≤ scoreLHS (toBij81 q).f := by omega
  have hb59 : (toBij81 q).f 59 = 0 := by simpa [h59] using toBij81_apply q 59
  have hb71 : (toBij81 q).f 71 = 80 := by simpa [h71] using toBij81_apply q 71
  have hb79 : (toBij81 q).f 79 = 8 := by simpa [h79] using toBij81_apply q 79
  obtain ⟨h35, h29, h39⟩ := H4R1_Core.H4_to_12core (toBij81 q) hb59 hb71 hb79 hgt
  have decode : ∀ (i : Fin 81) (r c : Fin 9), (toBij81 q).f i.val = 9 * r.val + c.val → q i = (r, c) := by
    intro i r c heq
    have h1 := toBij81_apply q i; rw [heq] at h1
    have hlt1 := (q i).2.isLt; have hlt2 := c.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have q35 : q 35 = (0, 1) ∨ q 35 = (1, 0) :=
    h35.imp (decode 35 (0 : Fin 9) (1 : Fin 9)) (decode 35 (1 : Fin 9) (0 : Fin 9))
  have q29 : q 29 = (7, 8) ∨ q 29 = (8, 7) :=
    h29.imp (decode 29 (7 : Fin 9) (8 : Fin 9)) (decode 29 (8 : Fin 9) (7 : Fin 9))
  have q39 : q 39 = (7, 0) ∨ q 39 = (8, 0) ∨ q 39 = (8, 1) := by
    rcases h39 with h | h | h
    · exact Or.inl (decode 39 7 0 h)
    · exact Or.inr (Or.inl (decode 39 8 0 h))
    · exact Or.inr (Or.inr (decode 39 8 1 h))
  have hle := hcore q35 q29 q39
  omega

end DelacorteBridge9
