import Drift

namespace F03

/-- History-free single-epoch recurrence starting from a reset `epoch m z z = 0`,
    `epoch m z (z + 1) = clock m z`, following the exact F03 recurrence thereafter. -/
def epoch (m z : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if n < z then 0
    else if n = z then clock m z
    else Int.natAbs ((epoch m z n : ℤ) - (Nat.gcd (epoch m z n) (clock m n) : ℤ))

theorem epoch_reset (m z : ℕ) : epoch m z z = 0 ∧ epoch m z (z + 1) = clock m z := by
  constructor
  · cases z with
    | zero => rfl
    | succ k => simp [epoch]
  · simp [epoch]

theorem epoch_step (m z n : ℕ) (hn : z < n) :
    epoch m z (n + 1) =
      Int.natAbs ((epoch m z n : ℤ) - (Nat.gcd (epoch m z n) (clock m n) : ℤ)) := by
  simp only [epoch]
  rw [if_neg (by omega), if_neg (by omega)]

/-- Fast pure-ℕ executable mirror of `epoch` on `[z + 1, z + 1 + k]` for kernel verification. -/
def epochStep (m z : ℕ) : ℕ → ℕ
  | 0 => clock m z
  | k + 1 =>
    let v := epochStep m z k
    let c := clock m (z + 1 + k)
    if v = 0 then c else v - Nat.gcd v c

theorem epochStep_eq (m z : ℕ) : ∀ k, epoch m z (z + 1 + k) = epochStep m z k := by
  intro k
  induction k with
  | zero =>
    simp [epochStep, epoch]
  | succ k ih =>
    rw [show z + 1 + (k + 1) = (z + 1 + k) + 1 by omega]
    rw [epoch_step m z (z + 1 + k) (by omega), ih]
    dsimp only [epochStep]
    by_cases hv : epochStep m z k = 0
    · rw [if_pos hv, hv]
      simp
    · rw [if_neg hv]
      have hle : Nat.gcd (epochStep m z k) (clock m (z + 1 + k)) ≤ epochStep m z k :=
        Nat.gcd_le_left _ (Nat.pos_of_ne_zero hv)
      rw [← Int.ofNat_sub hle]
      rfl

/-- Elementary trial-division primality certificate up to `b + 1 > sqrt p`. -/
private theorem checkedPrime (p b : ℕ) (h : 2 ≤ p) (hs : p < (b + 2) ^ 2)
    (ht : Nat.rec (motive := fun _ => Bool) true
      (fun i ok => (p % (i + 2) != 0) && ok) b = true) : p.Prime := by
  have ht' : ∀ d : ℕ, 2 ≤ d → d ≤ b + 1 → p % d ≠ 0 := by
    clear hs
    induction b with
    | zero => intro d h1 h2; omega
    | succ b ih =>
      change ((p % (b + 2) != 0) && Nat.rec (motive := fun _ => Bool) true
        (fun i ok => (p % (i + 2) != 0) && ok) b) = true at ht
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
      intro d hd hd'
      by_cases he : d = b + 2
      · subst d; simpa using h1
      exact ih h2 d hd (by omega)
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h, ?_⟩
  intro d hd hd' hm
  have hlt : p.sqrt < b + 2 := Nat.sqrt_lt.mpr (by simpa [sq] using hs)
  exact ht' d hd (by omega) (Nat.mod_eq_zero_of_dvd hm)

private def allPos (m z : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (0 < epochStep m z k) && allPos m z k

private theorem allPos_spec (m z : ℕ) :
    ∀ n, allPos m z n = true → ∀ k, k < n → 0 < epochStep m z k := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    change ((0 < epochStep m z n) && allPos m z n) = true at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : k = n
    · subst he; simpa using h1
    · exact ih h2 k (by omega)

/-- History-free barrier 1 (m = 1): starting from the prime reset `z = 13` reaches a composite zero `21`. -/
theorem barrier_prime_reset_m1 :
    (clock 1 13).Prime ∧
    epoch 1 13 13 = 0 ∧
    (∀ i, 13 < i → i < 21 → 0 < epoch 1 13 i) ∧
    epoch 1 13 21 = 0 ∧
    ¬ (clock 1 21).Prime := by
  have hpos : allPos 1 13 7 = true := by decide +kernel
  refine ⟨by decide, (epoch_reset 1 13).1, ?_, ?_, by decide⟩
  · intro i hi1 hi2
    have hk : i = 13 + 1 + (i - 14) := by omega
    rw [hk, epochStep_eq]
    exact allPos_spec 1 13 7 hpos (i - 14) (by omega)
  · rw [show (21 : ℕ) = 13 + 1 + 7 by rfl, epochStep_eq]
    decide +kernel

/-- History-free barrier 2 (m = 5): starting from the prime reset `z = 3` (`5*3+4 = 19` prime)
    reaches a composite zero `z' = 7` (`5*7+4 = 39` composite). -/
theorem barrier_prime_reset_m5 :
    (clock 5 3).Prime ∧
    epoch 5 3 3 = 0 ∧
    (∀ i, 3 < i → i < 7 → 0 < epoch 5 3 i) ∧
    epoch 5 3 7 = 0 ∧
    ¬ (clock 5 7).Prime := by
  have hpos : allPos 5 3 3 = true := by decide +kernel
  refine ⟨by decide, (epoch_reset 5 3).1, ?_, ?_, by decide⟩
  · intro i hi1 hi2
    have hk : i = 3 + 1 + (i - 4) := by omega
    rw [hk, epochStep_eq]
    exact allPos_spec 5 3 3 hpos (i - 4) (by omega)
  · rw [show (7 : ℕ) = 3 + 1 + 3 by rfl, epochStep_eq]
    decide +kernel

/-- History-free barrier 3 (A261308 / m = 8): starting from the prime reset `z = 29`
    (`8*29+7 = 239` prime), at `i = 58` (jump #9, still positive with no intervening zero)
    the gcd `d = 157` with cofactor `M = 11` violates BOTH `d ≤ 9 * M` and the square bound
    `d ≤ M ^ 2` of `A261308.R1.H2.R1.H2.R1.H2`. -/
theorem barrier_a261308_H2_z29 :
    (clock 8 29).Prime ∧
    epoch 8 29 29 = 0 ∧
    (∀ i, 29 < i → i ≤ 58 → 0 < epoch 8 29 i) ∧
    157 ∣ epoch 8 29 58 ∧
    8 * (58 + epoch 8 29 58) + 7 = 157 * 11 ∧
    9 * 11 < 157 ∧
    ¬ (157 ≤ 11 ^ 2) := by
  have hv : epoch 8 29 58 = 157 := by
    rw [show (58 : ℕ) = 29 + 1 + 28 by rfl, epochStep_eq]
    decide +kernel
  have hpr : (clock 8 29).Prime :=
    checkedPrime 239 14 (by decide) (by decide) (by decide +kernel)
  have hpos : allPos 8 29 29 = true := by decide +kernel
  refine ⟨hpr, (epoch_reset 8 29).1, ?_, ?_, ?_, by decide, by decide⟩
  · intro i hi1 hi2
    have hk : i = 29 + 1 + (i - 30) := by omega
    rw [hk, epochStep_eq]
    exact allPos_spec 8 29 29 hpos (i - 30) (by omega)
  · rw [hv]
  · rw [hv]

/-- History-free barrier 4 (A261308 / m = 8, larger prime reset `z = 962`, `8*962+7 = 7703` prime):
    at `i = 1086` (jump #13, `epoch 8 962 1086 = 6956 = 1739 * 4`, strictly partial jump inside the
    same epoch with no intervening zero), `d = 1739` and cofactor `M = 37` satisfy `9 * 37 < 1739`
    and `¬ (1739 ≤ 37 ^ 2)`. -/
theorem barrier_a261308_H2_z962 :
    (clock 8 962).Prime ∧
    epoch 8 962 962 = 0 ∧
    (∀ i, 962 < i → i ≤ 1086 → 0 < epoch 8 962 i) ∧
    1739 ∣ epoch 8 962 1086 ∧
    8 * (1086 + epoch 8 962 1086) + 7 = 1739 * 37 ∧
    9 * 37 < 1739 ∧
    ¬ (1739 ≤ 37 ^ 2) := by
  have hv : epoch 8 962 1086 = 6956 := by
    rw [show (1086 : ℕ) = 962 + 1 + 123 by rfl, epochStep_eq]
    decide +kernel
  have hpr : (clock 8 962).Prime :=
    checkedPrime 7703 87 (by decide) (by decide) (by decide +kernel)
  have hpos : allPos 8 962 124 = true := by decide +kernel
  refine ⟨hpr, (epoch_reset 8 962).1, ?_, ?_, ?_, by decide, by decide⟩
  · intro i hi1 hi2
    have hk : i = 962 + 1 + (i - 963) := by omega
    rw [hk, epochStep_eq]
    exact allPos_spec 8 962 124 hpos (i - 963) (by omega)
  · rw [hv]; exact ⟨4, by decide⟩
  · rw [hv]

#print axioms barrier_prime_reset_m1
#print axioms barrier_prime_reset_m5
#print axioms barrier_a261308_H2_z29
#print axioms barrier_a261308_H2_z962

end F03
