import Mathlib

namespace A000961Threshold
open Finset

def inverse (p : ℕ) : ℚ := (p : ℚ)⁻¹

def complement (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1 - inverse p)

def score (s : Finset ℕ) : ℚ := 5 * (∑ p ∈ s, inverse p) + 4 * complement s

/-- Trial division through 28 suffices below 809. The comparison uses only natural arithmetic. -/
def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && (List.range 29).all
  (fun m => decide (m < 2 ∨ n < m * m ∨ n % m ≠ 0))

private theorem primeTest_spec (n : ℕ) (hn : n < 809) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Nat.prime_def_le_sqrt, Nat.le_sqrt, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h, ht⟩
    refine ⟨h, fun m hm hs => ?_⟩
    have hm' : m < 29 := by
      by_contra! h
      have h' := Nat.mul_self_le_mul_self h
      omega
    rcases ht m hm' with r | r | r <;> omega
  · rintro ⟨h, ht⟩
    refine ⟨h, fun m _ => ?_⟩
    by_cases a : m < 2
    · exact Or.inl a
    by_cases b : n < m * m
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (ht m (by omega) (by omega)))

def primesBelow : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
   61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
   139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
   317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
   619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
   733, 739, 743, 751, 757, 761, 769, 773, 787, 797]

def low : Finset ℕ := primesBelow.toFinset
def high : Finset ℕ := insert 809 low

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem prime_table :
    (List.range 809).filter (fun p => primeTest p && decide (p % 2 = 1)) = primesBelow := by
  decide +kernel

private theorem mem_low {p : ℕ} : p ∈ low ↔ p < 809 ∧ p.Prime ∧ p % 2 = 1 := by
  change p ∈ primesBelow.toFinset ↔ _
  rw [List.mem_toFinset, ← prime_table]
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨lt, prime, odd⟩
    exact ⟨lt, (primeTest_spec p lt).mp prime, odd⟩
  · rintro ⟨lt, prime, odd⟩
    exact ⟨lt, (primeTest_spec p lt).mpr prime, odd⟩
private theorem inverse_le_one (p : ℕ) : inverse p ≤ 1 := by
  by_cases h : p = 0
  · simp [inverse, h]
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  simpa [inverse] using (inv_le_inv₀ (by linarith : (0 : ℚ) < p) (by norm_num : (0 : ℚ) < 1)).2 hp

private theorem coeff_nonneg (s : Finset ℕ) : 0 ≤ 5 - 4 * complement s := by
  have h : complement s ≤ 1 := Finset.prod_le_one
    (fun p _ => sub_nonneg.mpr (inverse_le_one p))
    (fun p _ => sub_le_self _ (by dsimp [inverse]; positivity))
  linarith

private theorem score_insert (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) :
    score (insert p s) = score s + inverse p * (5 - 4 * complement s) := by
  simp only [score, complement, sum_insert hp, prod_insert hp]
  ring

private theorem step_le (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) :
    score s ≤ score (insert p s) := by
  rw [score_insert s p hp]
  apply le_add_of_nonneg_right
  exact mul_nonneg (by dsimp [inverse]; positivity) (coeff_nonneg s)

theorem score_mono (s t : Finset ℕ) (hst : s ⊆ t) : score s ≤ score t := by
  by_cases eq : s = t
  · simp [eq]
  obtain ⟨p, hp, hs⟩ := ssubset_iff_exists_subset_erase.mp (Finset.ssubset_iff_subset_ne.mpr ⟨hst, eq⟩)
  exact (score_mono s (t.erase p) hs).trans (by
    simpa [insert_erase hp] using step_le (t.erase p) p (notMem_erase p t))
termination_by t.card
decreasing_by exact card_erase_lt_of_mem hp

theorem extremal (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p % 2 = 1)
    (hc : s.card ≤ low.card) : score s ≤ score low := by
  by_cases sub : s ⊆ low
  · exact score_mono s low sub
  obtain ⟨p, hps, hpl⟩ := Finset.not_subset.mp sub
  have nl : ¬ low ⊆ s := by
    intro h
    exact sub (eq_of_subset_of_card_le h hc).symm.subset
  obtain ⟨q, hql, hqs⟩ := Finset.not_subset.mp nl
  have hqp : q < p := by
    have h := (mem_low.mp hql).1
    have : ¬ p < 809 := fun a => hpl (mem_low.mpr ⟨a, hs p hps⟩)
    omega
  have hq : q ∉ s.erase p := fun h => hqs (mem_of_mem_erase h)
  have hc' : (insert q (s.erase p)).card ≤ low.card := by
    rw [card_insert_of_notMem hq, card_erase_of_mem hps]
    have := card_pos.mpr ⟨p, hps⟩
    omega
  have hs' : ∀ r ∈ insert q (s.erase p), r.Prime ∧ r % 2 = 1 := by
    intro r hr
    rcases mem_insert.mp hr with e | e
    · subst r; exact (mem_low.mp hql).2
    · exact hs r (mem_of_mem_erase e)
  have hi : inverse p ≤ inverse q := by
    have pp : (0 : ℚ) < p := by exact_mod_cast (hs p hps).1.pos
    have qp : (0 : ℚ) < q := by exact_mod_cast (mem_low.mp hql).2.1.pos
    exact (inv_le_inv₀ pp qp).mpr (by exact_mod_cast hqp.le)
  have step : score s ≤ score (insert q (s.erase p)) := by
    calc
      score s = score (insert p (s.erase p)) := by rw [insert_erase hps]
      _ ≤ score (insert q (s.erase p)) := by
        rw [score_insert _ _ (notMem_erase p s), score_insert _ _ hq]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hi (coeff_nonneg _)) _
  have drop : (insert q (s.erase p)).sum id < s.sum id := by
    rw [sum_insert hq, ← sum_erase_add s id hps]
    simp only [id_eq]; omega
  exact step.trans (extremal _ hs' hc')
termination_by s.sum id
decreasing_by exact drop

/-- The integer inequality used as the first hypothesis of R2.H2.R1.H1. -/
def passes (s : Finset ℕ) : Prop :=
  9 * (∏ p ∈ s, (p : ℤ)) ≤ 5 * (∑ p ∈ s, ∏ q ∈ s.erase p, (q : ℤ))
    + 4 * (∏ p ∈ s, ((p : ℤ) - 1))

theorem passes_iff (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) : passes s ↔ 9 ≤ score s := by
  let n : ℚ := ∏ p ∈ s, (p : ℚ)
  have hn : 0 < n := Finset.prod_pos (fun p hp => by exact_mod_cast hs p hp)
  have hsums : (∑ p ∈ s, inverse p) * n = ∑ p ∈ s, ∏ q ∈ s.erase p, (q : ℚ) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    have pp : (p : ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne'
    dsimp only [n, inverse]
    calc
      (p : ℚ)⁻¹ * (∏ q ∈ s, (q : ℚ)) =
          (p : ℚ)⁻¹ * ((∏ q ∈ s.erase p, (q : ℚ)) * p) := by rw [prod_erase_mul _ _ hp]
      _ = _ := by field_simp
  have hprod : complement s * n = ∏ p ∈ s, ((p : ℚ) - 1) := by
    dsimp only [complement, n]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p : ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne'
    dsimp only [inverse]
    field_simp
  have scaled : score s * n = 5 * (∑ p ∈ s, ∏ q ∈ s.erase p, (q : ℚ))
      + 4 * (∏ p ∈ s, ((p : ℚ) - 1)) := by
    simp only [score, add_mul, mul_assoc, hsums, hprod]
  constructor
  · intro h
    have hr : 9 * n ≤ score s * n := by
      rw [scaled]
      dsimp only [n]
      unfold passes at h
      have hh := (Int.cast_le (R := ℚ)).mpr h
      simpa only [Int.cast_mul, Int.cast_sum, Int.cast_prod, Int.cast_add, Int.cast_sub,
        Int.cast_natCast, Int.cast_one, Int.cast_ofNat] using hh
    by_contra! hh
    exact (not_lt_of_ge hr) (mul_lt_mul_of_pos_right hh hn)
  · intro h
    have hr := mul_le_mul_of_nonneg_right h hn.le
    rw [scaled] at hr
    dsimp only [n] at hr
    unfold passes
    apply (Int.cast_le (R := ℚ)).mp
    simpa only [Int.cast_mul, Int.cast_sum, Int.cast_prod, Int.cast_add, Int.cast_sub,
      Int.cast_natCast, Int.cast_one, Int.cast_ofNat] using hr

/-- The three exact integer masses under adjoining one new prime. -/
private def masses : List ℕ → ℤ × ℤ × ℤ
  | [] => (1, 1, 0)
  | p :: ps =>
    let m := masses ps
    (p * m.1, (p - 1 : ℤ) * m.2.1, m.1 + p * m.2.2)

private theorem erase_sum_insert (u : Finset ℕ) (p : ℕ) (hp : p ∉ u) :
    (∑ r ∈ insert p u, ∏ q ∈ (insert p u).erase r, (q : ℤ)) =
      (∏ r ∈ u, (r : ℤ)) + p * (∑ r ∈ u, ∏ q ∈ u.erase r, (q : ℤ)) := by
  rw [sum_insert hp, erase_insert hp, Finset.mul_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro r hr
  have hpr : p ≠ r := fun e => hp (e.symm ▸ hr)
  rw [erase_insert_of_ne hpr, prod_insert (notMem_mono (erase_subset _ _) hp)]

private theorem masses_spec (ps : List ℕ) (nodup : ps.Nodup) :
    masses ps = ((∏ p ∈ ps.toFinset, (p : ℤ)), (∏ p ∈ ps.toFinset, ((p : ℤ) - 1)),
      ∑ p ∈ ps.toFinset, ∏ q ∈ ps.toFinset.erase p, (q : ℤ)) := by
  induction ps with
  | nil => simp [masses]
  | cons p ps ih =>
    have h := List.nodup_cons.mp nodup
    have hp : p ∉ ps.toFinset := by simpa using h.1
    simp only [masses, ih h.2, List.toFinset_cons, prod_insert hp, erase_sum_insert ps.toFinset p hp]

private def passesTest (ps : List ℕ) : Bool :=
  let m := masses ps
  decide (9 * m.1 ≤ 5 * m.2.2 + 4 * m.2.1)

private theorem passesTest_spec (ps : List ℕ) (h : ps.Nodup) :
    passesTest ps = true ↔ passes ps.toFinset := by simp [passesTest, masses_spec ps h, passes]
private theorem low_nodup : primesBelow.Nodup := by decide +kernel

theorem low_size : low.card = 138 := by
  rw [low, List.toFinset_card_of_nodup low_nodup]
  rfl

theorem low_score : score low < 9 := by
  have checked : passesTest primesBelow = false := by decide +kernel
  apply lt_of_not_ge
  intro h
  have hp := (passes_iff low (fun _ h => (mem_low.mp h).2.1.pos)).mpr h
  have yes := (passesTest_spec _ low_nodup).mpr hp
  simp [checked] at yes

theorem high_score : 9 ≤ score high := by
  have nd : (809 :: primesBelow).Nodup := by decide +kernel
  have checked : passesTest (809 :: primesBelow) = true := by decide +kernel
  have hp : passes high := by
    simpa only [List.toFinset_cons, high, low] using (passesTest_spec _ nd).mp checked
  apply (passes_iff high ?_).mp hp
  intro p h
  rcases mem_insert.mp h with e | e
  · subst p; decide
  · exact (mem_low.mp e).2.1.pos

/-- Both necessary conditions apply to the integer screening inequality of H1. -/
theorem necessary (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p) (h : passes s) :
    139 ≤ s.card ∧ ∃ p ∈ s, 809 ≤ p := by
  have hp : ∀ p ∈ s, p.Prime ∧ p % 2 = 1 := fun p h => ⟨(hs p h).1, Nat.odd_iff.mp (hs p h).2⟩
  have bound := (passes_iff s (fun p h => (hs p h).1.pos)).mp h
  constructor
  · by_contra! small
    have maxBound := extremal s hp (by rw [low_size]; omega)
    exact (not_lt_of_ge (bound.trans maxBound)) low_score
  · by_contra! small
    have sub : s ⊆ low := fun p h => mem_low.mpr ⟨small p h, hp p h⟩
    exact (not_lt_of_ge (bound.trans (score_mono s low sub))) low_score

/-- The initial odd primes through 809 attain the two thresholds simultaneously. -/
theorem attainable :
    (∀ p ∈ high, p.Prime ∧ Odd p) ∧ high.card = 139 ∧
    809 ∈ high ∧ (∀ p ∈ high, p ≤ 809) ∧ passes high := by
  have hp : ∀ p ∈ high, p.Prime ∧ Odd p := by
    intro p h
    rcases mem_insert.mp h with e | e
    · subst p; exact ⟨by norm_num, by decide⟩
    · exact ⟨(mem_low.mp e).2.1, Nat.odd_iff.mpr (mem_low.mp e).2.2⟩
  refine ⟨hp, ?_, mem_insert_self _ _, ?_, (passes_iff high (fun p h => (hp p h).1.pos)).mpr high_score⟩
  · have hx : 809 ∉ low := fun h => (Nat.lt_irrefl 809) (mem_low.mp h).1
    rw [high, card_insert_of_notMem hx, low_size]
  · intro p h
    rcases mem_insert.mp h with e | e
    · exact e.le
    · exact (mem_low.mp e).1.le

#print axioms necessary
#print axioms attainable
end A000961Threshold

