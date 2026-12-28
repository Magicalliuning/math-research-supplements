import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Explicit divisor certificates for the first exponents after 26,139,137.
The factor at index `i` belongs to exponent `26139138 + i`. The checker tries
all three members, using binary modular exponentiation with bounded residues. -/

namespace ThabitFrontier

/-- The first-kind Thabit number at exponent `n`. -/
def thabitNumber (n : ℕ) : ℕ := 3 * 2 ^ n - 1

/-- Square and multiply using the low `bits` bits of `e`. -/
private def pow2Mod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % d
  | bits + 1, e =>
    let x := pow2Mod d bits (e / 2)
    (x * x * (if e % 2 = 0 then 1 else 2)) % d

private theorem pow2Mod_spec (d bits e : ℕ) (he : e < 2 ^ bits) :
    pow2Mod d bits e ≡ 2 ^ e [MOD d] := by
  induction bits generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [pow2Mod, Nat.ModEq]
  | succ bits ih =>
    have half : e / 2 < 2 ^ bits := by rw [pow_succ] at he; omega
    have sq := (ih (e / 2) half).mul (ih (e / 2) half)
    change (_ % d) ≡ _ [MOD d]
    by_cases even : e % 2 = 0
    · simp only [if_pos even, mul_one]
      calc
        _ ≡ _ [MOD d] := Nat.mod_modEq ..
        _ ≡ _ [MOD d] := sq
        _ = 2 ^ e := by rw [← pow_add, show e / 2 + e / 2 = e by omega]
    · simp only [if_neg even]
      calc
        _ ≡ _ [MOD d] := Nat.mod_modEq ..
        _ ≡ _ [MOD d] := sq.mul_right 2
        _ = 2 ^ e := by rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

/-- A proper divisor certifies that a member is composite. -/
def ProperDivisor (d a : ℕ) : Prop := 1 < d ∧ d < a ∧ d ∣ a

/-- The three alternatives match the three primality hypotheses of the Thabit rule. -/
def Witness (n d : ℕ) : Prop :=
  ProperDivisor d (thabitNumber (n - 1)) ∨ ProperDivisor d (thabitNumber n) ∨
    ProperDivisor d (9 * 2 ^ (2 * n - 1) - 1)

private def checkMember (d c e : ℕ) : Bool :=
  decide (1 < d ∧ d < 2 ^ 64 ∧ 64 ≤ e ∧ e < 2 ^ 26 ∧
    (c * pow2Mod d 26 e) % d = 1)

private theorem checkMember_sound {d c e : ℕ} (hc : 2 ≤ c)
    (h : checkMember d c e = true) : ProperDivisor d (c * 2 ^ e - 1) := by
  obtain ⟨hd, hcap, hlo, hhi, hrem⟩ := of_decide_eq_true h
  have lower : (2 : ℕ) ^ 64 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hlo
  have hlarge : 2 * 2 ^ e ≤ c * 2 ^ e := Nat.mul_le_mul_right _ hc
  refine ⟨hd, by omega, ?_⟩
  have hr : c * pow2Mod d 26 e ≡ 1 [MOD d] := by
    change _ = 1 % d
    rwa [Nat.mod_eq_of_lt hd]
  exact (hr.symm.trans ((pow2Mod_spec d 26 e hhi).mul_left c)).dvd'

private def check (n d : ℕ) : Bool :=
  checkMember d 3 (n - 1) || checkMember d 3 n || checkMember d 9 (2 * n - 1)

private theorem check_sound {n d : ℕ} (h : check n d = true) : Witness n d := by
  simp only [check, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inl (checkMember_sound (by decide : 2 ≤ 3) h)
  · exact Or.inr (Or.inl (checkMember_sound (by decide : 2 ≤ 3) h))
  · exact Or.inr (Or.inr (checkMember_sound (by decide : 2 ≤ 9) h))

private def checkBlock : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: ds => check n d && checkBlock (n + 1) ds

private theorem checkBlock_sound (n : ℕ) (ds : List ℕ) (h : checkBlock n ds = true)
    (i : ℕ) (hi : i < ds.length) : Witness (n + i) ds[i] := by
  induction ds generalizing n i with
  | nil => simp at hi
  | cons d ds ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using check_sound head
    | succ i =>
      simpa only [Nat.add_right_comm, Nat.succ_eq_add_one, List.getElem_cons_succ,
        Nat.add_assoc, Nat.add_comm 1 i] using
        ih (n + 1) tail i (by simpa using hi)

/-- One explicit divisor for each successive exponent, in increasing exponent order. -/
def factors : List ℕ := [
  5, 23, 13, 5, 5, 11, 7, 5, 5, 7, 47, 5, 5, 83, 11, 5,
  5, 19, 7, 5, 5, 7, 23, 5, 5, 11, 13, 5, 5, 479, 7, 5,
  5, 7, 11, 5, 5, 61, 13, 5, 5, 37, 7, 5, 5, 7, 167, 5,
  5, 53, 13, 5, 5, 19, 7, 5, 5, 7, 67, 5, 5, 23, 13, 5,
  5, 11, 7, 5, 5, 7, 577, 5, 5, 11971, 11, 5, 5, 23, 7, 5,
  5, 7, 491, 5, 5, 11, 13, 5, 5, 19, 7, 5, 5, 7, 11, 5,
  5, 61, 13, 5, 5, 53, 7, 5, 5, 7, 71, 5, 5, 163, 13, 5,
  5, 37, 7, 5, 5, 7, 29, 5, 5, 23, 13, 5, 5, 11, 7, 5,
  5, 7, 1297, 5, 5, 23, 11, 5, 5, 47, 7, 5, 5, 7, 71, 5,
  5, 11, 13, 5, 5, 23, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5,
  5, 19, 7, 5, 5, 7, 23, 5, 5, 1567, 13, 5, 5, 29, 7, 5,
  5, 7, 137, 5, 5, 107, 13, 5, 5, 11, 7, 5, 5, 7, 67, 5,
  5, 23, 11, 5, 5, 19, 7, 5, 5, 7, 29, 5, 5, 11, 13, 5,
  5, 23, 7, 5, 5, 7, 11, 5, 5, 47, 13, 5, 5, 23, 7, 5,
  5, 7, 23, 5, 5, 29, 13, 5, 5, 19, 7, 5, 5, 7, 439, 5,
  5, 1279, 13, 5, 5, 11, 7, 5, 5, 7, 1153, 5, 5, 23, 11, 5,
  5, 29, 7, 5, 5, 7, 887, 5, 5, 11, 13, 5, 5, 19, 7, 5,
  5, 7, 11, 5, 5, 61, 13, 5, 5, 23, 7, 5, 5, 7, 23, 5,
  5, 39625897, 13, 5, 5, 37, 7, 5, 5, 7, 23, 5, 5, 32933, 13, 5,
  5, 11, 7, 5, 5, 7, 53, 5, 5, 29, 11, 5, 5, 71, 7, 5,
  5, 7, 67, 5, 5, 11, 13, 5, 5, 37, 7, 5, 5, 7, 11, 5,
  5, 61, 13, 5, 5, 19, 7, 5, 5, 7, 15287, 5, 5, 79, 13, 5,
  5, 23, 7, 5, 5, 7, 23, 5, 5, 53, 13, 5, 5, 11, 7, 5,
  5, 7, 29, 5, 5, 193, 11, 5, 5, 19, 7, 5, 5, 7, 137, 5,
  5, 11, 13, 5, 5, 47, 7, 5, 5, 7, 11, 5, 5, 23, 13, 5,
  5, 37, 7, 5, 5, 7, 181, 5, 5, 2579, 13, 5, 5, 19, 7, 5,
  5, 7, 23, 5, 5, 71, 13, 5, 5, 11, 7, 5, 5, 7, 23, 5,
  5, 163, 11, 5, 5, 37, 7, 5, 5, 7, 431, 5, 5, 11, 13, 5,
  5, 19, 7, 5, 5, 7, 11, 5, 5, 23, 13, 5, 5, 167, 7, 5,
  5, 7, 53, 5, 5, 193, 13, 5, 5, 23, 7, 5, 5, 7, 313, 5,
  5, 29, 13, 5, 5, 11, 7, 5, 5, 7, 23, 5, 5, 47, 11, 5,
  5, 6719, 7, 5, 5, 7, 167, 5, 5, 11, 13, 5, 5, 29, 7, 5,
  5, 7, 11, 5, 5, 23, 13, 5, 5, 19, 7, 5, 5, 7, 71, 5,
  5, 23, 13, 5, 5, 239, 7, 5, 5, 7, 29, 5, 5, 131, 13, 5,
  5, 11, 7, 5, 5, 7, 23, 5, 5, 11113, 11, 5, 5, 19, 7, 5,
  5, 7, 23, 5, 5, 11, 13, 5, 5, 53, 7, 5, 5, 7, 11, 5,
  5, 61, 13, 5, 5, 37, 7, 5, 5, 7, 67, 5, 5, 23, 13, 5,
  5, 19, 7, 5, 5, 7, 1597, 5, 5, 59, 13, 5, 5, 11, 7, 5,
  5, 7, 1626013, 5, 5, 197, 11, 5, 5, 23, 7, 5, 5, 7, 23, 5,
  5, 11, 13, 5, 5, 19, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5,
  5, 191, 7, 5, 5, 7, 577, 5, 5, 23, 13, 5, 5, 37, 7, 5,
  5, 7, 59, 5, 5, 23, 13, 5, 5, 11, 7, 5, 5, 7, 131, 5,
  5, 53, 11, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 11, 13, 5,
  5, 37, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 19, 7, 5,
  5, 7, 29, 5, 5, 5303, 13, 5, 5, 24239, 7, 5, 5, 7, 67, 5,
  5, 23, 13, 5, 5, 11, 7, 5, 5, 7, 547, 5, 5, 29, 11, 5,
  5, 19, 7, 5, 5, 7, 341756273, 5, 5, 11, 13, 5, 5, 23, 7, 5,
  5, 7, 11, 5, 5, 47, 13, 5, 5, 29, 7, 5, 5, 7, 179, 5,
  5, 47, 13, 5, 5, 19, 7, 5, 5, 7, 53, 5, 5, 23, 13, 5,
  5, 11, 7, 5, 5, 7, 29, 5, 5, 23, 11, 5, 5, 37, 7, 5,
  5, 7, 2551, 5, 5, 11, 13, 5, 5, 19, 7, 5, 5, 7, 11, 5,
  5, 29, 13, 5, 5]

-- Both closed computations reduce in the kernel. The table length fixes the inclusive endpoint.
set_option maxRecDepth 8192 in
theorem factors_length : factors.length = 821 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem factors_checked : checkBlock 26139138 factors = true := by decide +kernel

/-- Look up a proper divisor of at least one of the three members at any covered exponent. -/
theorem properDivisor_at {n : ℕ} (lo : 26139138 ≤ n) (hi : n ≤ 26139958) :
    Witness n (factors[n - 26139138]'(by rw [factors_length]; omega)) := by
  have index : n - 26139138 < factors.length := by rw [factors_length]; omega
  have h := checkBlock_sound 26139138 factors factors_checked (n - 26139138) index
  rwa [Nat.add_sub_of_le lo] at h

private theorem ProperDivisor.not_prime {d a : ℕ} (h : ProperDivisor d a) : ¬ a.Prime := by
  intro hp
  obtain ⟨hd, hlt, hdvd⟩ := h
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- No exponent in this inclusive interval satisfies all three Thabit primality conditions. -/
theorem no_prime_triple {n : ℕ} (lo : 26139138 ≤ n) (hi : n ≤ 26139958) :
    ¬ ((thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) := by
  rintro ⟨hp, hq, hr⟩
  rcases properDivisor_at lo hi with h | h | h
  · exact h.not_prime hp
  · exact h.not_prime hq
  · exact h.not_prime hr

#print axioms properDivisor_at
#print axioms no_prime_triple

/-- Transfer a verified block of proper divisors to every index in its interval. -/
private theorem excludes_block {lo n : ℕ} {ds : List ℕ} (hc : checkBlock lo ds = true)
    (hl : lo ≤ n) (hu : n < lo + ds.length) :
    ¬ ((thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) := by
  intro ⟨hp, hq, hr⟩
  have h := checkBlock_sound lo ds hc (n - lo) (by omega)
  rw [Nat.add_sub_of_le hl] at h
  rcases h with h | h | h
  · exact h.not_prime hp
  · exact h.not_prime hq
  · exact h.not_prime hr

private def factors26139960 : List ℕ := [
  7, 5, 5, 7, 23, 5, 5, 53, 13, 5, 5, 37, 7, 5, 5, 7, 47, 5, 5, 71, 13, 5,
  5, 11, 7, 5, 5, 7, 47, 5, 5, 23, 11, 5, 5, 349, 7, 5, 5, 7, 7963, 5, 5, 11,
  13, 5, 5, 23, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 19, 7, 5, 5, 7, 23, 5,
  5, 29207, 13, 5, 5, 101, 7, 5, 5, 7, 499, 5, 5, 29, 13, 5, 5, 11, 7, 5, 5, 7,
  1283, 5, 5, 23, 11, 5, 5, 19, 7, 5, 5, 7, 107, 5, 5, 11, 13, 5, 5, 29, 7, 5,
  5, 7, 11, 5, 5, 61, 13, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 59, 13, 5, 5, 19,
  7, 5, 5, 7, 23, 5, 5, 205993, 13, 5, 5, 11, 7, 5, 5, 7, 1153, 5, 5, 79, 11, 5,
  5, 37, 7, 5, 5, 7, 67, 5, 5, 11, 13, 5, 5, 19, 7, 5, 5, 7, 11, 5, 5, 61,
  13, 5, 5, 23, 7, 5, 5, 7, 59, 5, 5, 239, 13, 5, 5, 23, 7, 5, 5, 7, 23, 5,
  5, 191, 13, 5, 5, 11, 7, 5, 5, 7, 761, 5, 5, 47, 11, 5, 5, 53, 7, 5, 5, 7,
  29, 5, 5, 11, 13, 5, 5, 37, 7, 5, 5, 7, 11, 5, 5, 23, 13, 5, 5, 19, 7, 5,
  5, 7, 431, 5, 5, 29, 13, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 163, 13, 5, 5, 11,
  7, 5, 5, 7, 23, 5, 5, 101, 11, 5, 5, 19, 7, 5, 5, 7, 47, 5, 5, 11, 13, 5,
  5, 263, 7, 5, 5, 7, 11, 5, 5, 23, 13, 5, 5, 37, 7, 5, 5, 7, 29, 5, 5, 79,
  13, 5, 5, 19, 7, 5, 5, 7, 26113, 5, 5, 53, 13, 5, 5, 11, 7, 5, 5, 7, 23, 5,
  5, 29, 11, 5, 5, 37, 7, 5, 5, 7, 2267, 5, 5, 11, 13, 5, 5, 19, 7, 5, 5, 7,
  11, 5, 5, 23, 13, 5, 5, 29, 7, 5, 5, 7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block26139960 {n : ℕ} (hl : 26139960 ≤ n) (hu : n ≤ 26140323) :
    ¬ ((thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) := by
  have hc : checkBlock 26139960 factors26139960 = true := by decide +kernel
  have length_eq : factors26139960.length = 364 := by decide
  exact excludes_block hc hl (by rw [length_eq]; omega)

private def factors26140325 : List ℕ := [
  5, 5, 23, 13, 5, 5, 37, 7, 5, 5, 7, 137, 5, 5, 197, 13, 5, 5, 11, 7, 5, 5,
  7, 23, 5, 5, 1847, 11, 5, 5, 47, 7, 5, 5, 7, 23, 5, 5, 11, 13, 5, 5, 37, 7,
  5, 5, 7, 11, 5, 5, 29, 13, 5, 5, 19, 7, 5, 5, 7, 53, 5, 5, 23, 13, 5, 5,
  503, 7, 5, 5, 7, 191, 5, 5, 71, 13, 5, 5, 11, 7, 5, 5, 7, 1009, 5, 5, 3023, 11,
  5, 5, 19, 7, 5, 5, 7, 23, 5, 5, 11, 13, 5, 5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block26140325 {n : ℕ} (hl : 26140325 ≤ n) (hu : n ≤ 26140426) :
    ¬ ((thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) := by
  have hc : checkBlock 26140325 factors26140325 = true := by decide +kernel
  have length_eq : factors26140325.length = 102 := by decide
  exact excludes_block hc hl (by rw [length_eq]; omega)

private def factors26140428 : List ℕ := [
  7, 5, 5, 7, 11, 5, 5, 53, 13, 5, 5, 37, 7, 5, 5, 7, 181, 5, 5, 23, 13, 5,
  5, 19, 7, 5, 5, 7, 9817, 5, 5, 23, 13, 5, 5, 11, 7, 5, 5, 7, 307, 5, 5, 47,
  11, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 11, 13, 5, 5, 19, 7, 5, 5, 7, 11, 5,
  5, 61, 13, 5, 5, 599, 7, 5, 5, 7, 71, 5, 5, 487, 13, 5, 5, 37, 7, 5, 5, 7,
  29, 5, 5, 23, 13, 5, 5, 11, 7, 5, 5, 7, 47, 5, 5, 101, 11, 5, 5, 23, 7, 5,
  5, 7, 47, 5, 5, 11, 13, 5, 5, 23, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 19,
  7, 5, 5, 7, 239, 5, 5, 193, 13, 5, 5, 29, 7, 5, 5, 7, 6551, 5, 5, 23, 13, 5,
  5, 11, 7, 5, 5, 7, 131, 5, 5, 23, 11, 5, 5, 19, 7, 5, 5, 7, 29, 5, 5, 11,
  13, 5, 5, 23, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 37, 7, 5, 5, 7, 23, 5,
  5, 29, 13, 5, 5, 19, 7, 5, 5, 7, 167, 5, 5, 141311, 13, 5, 5, 11, 7, 5, 5, 7,
  67, 5, 5, 23, 11, 5, 5, 29, 7, 5, 5, 7, 6047, 5, 5, 11, 13, 5, 5, 19, 7, 5,
  5, 7, 11, 5, 5, 61, 13, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 3347, 13, 5, 5, 37,
  7, 5, 5, 7, 53, 5, 5, 499, 13, 5, 5, 11, 7, 5, 5, 7, 83, 5, 5, 23, 11, 5,
  5, 71, 7, 5, 5, 7, 167, 5, 5, 11, 13, 5, 5, 37, 7, 5, 5, 7, 11, 5, 5, 47,
  13, 5, 5, 19, 7, 5, 5, 7, 23, 5, 5, 47, 13, 5, 5, 142007, 7, 5, 5, 7, 23, 5,
  5, 193, 13, 5, 5, 11, 7, 5, 5, 7, 29, 5, 5, 263, 11, 5, 5, 19, 7, 5, 5, 7,
  67, 5, 5, 11, 13, 5, 5, 416661319, 7, 5, 5, 7, 11, 5, 5, 29, 13, 5, 5, 23, 7, 5,
  5, 7, 47, 5, 5, 21767, 13, 5, 5, 19, 7, 5, 5, 7, 23, 5, 5, 71, 13, 5, 5, 11,
  7, 5, 5, 7, 1153, 5, 5, 101, 11, 5, 5, 37, 7, 5, 5, 7, 59, 5, 5, 11, 13, 5,
  5, 19, 7, 5, 5, 7, 11, 5, 5, 23, 13, 5, 5, 3557, 7, 5, 5, 7, 313, 5, 5, 163]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block26140428 {n : ℕ} (hl : 26140428 ≤ n) (hu : n ≤ 26140867) :
    ¬ ((thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) := by
  have hc : checkBlock 26140428 factors26140428 = true := by decide +kernel
  have length_eq : factors26140428.length = 440 := by decide
  exact excludes_block hc hl (by rw [length_eq]; omega)

private def factors26140868 : List ℕ := [
  13, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 29, 13, 5, 5, 11, 7, 5, 5, 7, 23, 5,
  5, 79, 11, 5, 5, 11903, 7, 5, 5, 7, 563, 5, 5, 11, 13, 5, 5, 29, 7, 5, 5, 7,
  11, 5, 5, 23, 13, 5, 5, 19, 7, 5, 5, 7, 71, 5, 5, 167, 13, 5, 5, 23, 7, 5,
  5, 7, 29, 5, 5, 7253, 13, 5, 5, 11, 7, 5, 5, 7, 23, 5, 5, 193, 11, 5, 5, 19,
  7, 5, 5, 7, 71, 5, 5, 11, 13, 5, 5, 191, 7, 5, 5, 7, 11, 5, 5, 23, 13, 5,
  5, 37, 7, 5, 5, 7, 181, 5, 5, 23, 13, 5, 5, 19, 7, 5, 5, 7, 643, 5, 5, 47,
  13, 5, 5, 11, 7, 5, 5, 7, 23, 5, 5, 47, 11, 5, 5, 37, 7, 5, 5, 7, 23, 5,
  5, 11, 13, 5, 5, 19, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 239, 7, 5, 5, 7,
  67, 5, 5, 23, 13, 5, 5, 37, 7, 5, 5, 7, 1823, 5, 5, 53, 13, 5, 5, 11, 7, 5,
  5, 7, 47, 5, 5, 701, 11, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 11, 13, 5, 5, 37,
  7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 19, 7, 5, 5, 7, 29, 5, 5, 23, 13, 5,
  5, 53, 7, 5, 5, 7, 1153, 5, 5, 23, 13, 5, 5, 11, 7, 5, 5, 7, 431, 5, 5, 29,
  11, 5, 5, 19, 7, 5, 5, 7, 23, 5, 5, 11, 13, 5, 5, 269, 7, 5, 5, 7, 11, 5,
  5, 61, 13, 5, 5, 29, 7, 5, 5, 7, 53, 5, 5, 317, 13, 5, 5, 19, 7, 5, 5, 7,
  67, 5, 5, 23, 13, 5, 5, 11, 7, 5, 5, 7, 29, 5, 5, 163, 11, 5, 5, 23, 7, 5,
  5, 7, 83, 5, 5, 11, 13, 5, 5, 19, 7, 5, 5, 7, 11, 5, 5, 29, 13, 5, 5, 467,
  7, 5, 5, 7, 577, 5, 5, 107, 13, 5, 5, 37, 7, 5, 5, 7, 421, 5, 5, 23, 13, 5,
  5, 11, 7, 5, 5, 7, 19463, 5, 5, 23, 11, 5, 5, 8527, 7, 5, 5, 7, 1153, 5, 5, 11,
  13, 5, 5, 23, 7, 5, 5, 7, 11, 5, 5, 47, 13, 5, 5, 19, 7, 5, 5, 7, 23, 5,
  5, 47, 13, 5, 5, 103, 7, 5, 5, 7, 541, 5, 5, 29, 13, 5, 5, 11, 7, 5, 5, 7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block26140868 {n : ℕ} (hl : 26140868 ≤ n) (hu : n ≤ 26141307) :
    ¬ ((thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) := by
  have hc : checkBlock 26140868 factors26140868 = true := by decide +kernel
  have length_eq : factors26140868.length = 440 := by decide
  exact excludes_block hc hl (by rw [length_eq]; omega)

private def factors26141308 : List ℕ := [
  67, 5, 5, 23, 11, 5, 5, 19, 7, 5, 5, 7, 53, 5, 5, 11, 13, 5, 5, 23, 7, 5,
  5, 7, 11, 5, 5, 61, 13, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 191, 13, 5, 5, 19,
  7, 5, 5, 7, 29, 5, 5, 79, 13, 5, 5, 11, 7, 5, 5, 7, 47, 5, 5, 23, 11, 5,
  5, 37, 7, 5, 5, 7, 71, 5, 5, 11, 13, 5, 5, 19, 7, 5, 5, 7, 11, 5, 5, 61,
  13, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 431, 13, 5, 5, 29, 7, 5, 5, 7, 23, 5,
  5, 857, 13, 5, 5, 11, 7, 5, 5, 7, 463, 5, 5, 101, 11, 5, 5, 293, 7, 5, 5, 7,
  29, 5, 5, 11, 13, 5, 5, 37, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 19, 7, 5,
  5, 7, 523, 5, 5, 29, 13, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 59, 13, 5, 5, 11,
  7, 5, 5, 7, 307, 5, 5, 263, 11, 5, 5, 19, 7, 5, 5, 7, 2677, 5, 5, 11, 13, 5,
  5, 179, 7, 5, 5, 7, 11, 5, 5, 23, 13, 5, 5, 37, 7, 5, 5, 7, 29, 5, 5, 53,
  13, 5, 5, 19, 7, 5, 5, 7, 23, 5, 5, 359, 13, 5, 5, 11, 7, 5, 5, 7, 23, 5,
  5, 29, 11, 5, 5, 37, 7, 5, 5, 7, 137, 5, 5, 11, 13, 5, 5, 19, 7, 5, 5, 7,
  11, 5, 5, 23, 13, 5, 5, 29, 7, 5, 5, 7, 191, 5, 5, 379, 13, 5, 5, 23, 7, 5,
  5, 7, 49393, 5, 5, 5399, 13, 5, 5, 11, 7, 5, 5, 7, 23, 5, 5, 83, 11, 5, 5, 887,
  7, 5, 5, 7, 47, 5, 5, 11, 13, 5, 5, 37, 7, 5, 5, 7, 11, 5, 5, 23, 13, 5,
  5, 19, 7, 5, 5, 7, 47, 5, 5, 23, 13, 5, 5, 107, 7, 5, 5, 7, 421, 5, 5, 71,
  13, 5, 5, 11, 7, 5, 5, 7, 23, 5, 5, 79, 11, 5, 5, 19, 7, 5, 5, 7, 23, 5,
  5, 11, 13, 5, 5, 431, 7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 37, 7, 5, 5, 7,
  67, 5, 5, 23, 13, 5, 5, 19, 7, 5, 5, 7, 167, 5, 5, 29, 13, 5, 5, 11, 7, 5,
  5, 7, 293, 5, 5, 101, 11, 5, 5, 23, 7, 5, 5, 7, 23, 5, 5, 11, 13, 5, 5, 19]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block26141308 {n : ℕ} (hl : 26141308 ≤ n) (hu : n ≤ 26141747) :
    ¬ ((thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) := by
  have hc : checkBlock 26141308 factors26141308 = true := by decide +kernel
  have length_eq : factors26141308.length = 440 := by decide
  exact excludes_block hc hl (by rw [length_eq]; omega)

private def factors26141748 : List ℕ := [
  7, 5, 5, 7, 11, 5, 5, 61, 13, 5, 5, 47, 7, 5, 5, 7, 71, 5, 5, 23, 13, 5,
  5, 37, 7, 5, 5, 7, 29, 5, 5, 23, 13, 5, 5, 11, 7, 5, 5, 7, 53, 5, 5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem block26141748 {n : ℕ} (hl : 26141748 ≤ n) (hu : n ≤ 26141790) :
    ¬ ((thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) := by
  have hc : checkBlock 26141748 factors26141748 = true := by decide +kernel
  have length_eq : factors26141748.length = 43 := by decide
  exact excludes_block hc hl (by rw [length_eq]; omega)

private theorem first_member_divisor {e d : ℕ} (hc : checkMember d 3 e = true) :
    ProperDivisor d (thabitNumber e) := checkMember_sound (by decide) hc

/-- A proper divisor of the first member at exponent 26,141,791. -/
theorem divisor_26141791 : ProperDivisor 8195279190229 (thabitNumber 26141790) :=
  first_member_divisor (e:=26141790) (d:=8195279190229) (by decide +kernel)

/-- A proper divisor of the second member at exponent 26,140,427. -/
theorem divisor_26140427 : ProperDivisor 35130257430911 (thabitNumber 26140427) :=
  first_member_divisor (e:=26140427) (d:=35130257430911) (by decide +kernel)

/-- The verified divisor tables leave only the explicitly listed exponents in this interval. -/
theorem frontier_candidates {n : ℕ} (lo : 26139138 ≤ n) (hi : n ≤ 26141791)
    (hp : (thabitNumber (n - 1)).Prime ∧ (thabitNumber n).Prime ∧
      (9 * 2 ^ (2 * n - 1) - 1).Prime) :
    n = 26139959 ∨ n = 26140324 := by
  by_contra! h
  have h0 : n < 26139138 ∨ 26139958 < n := by
    by_contra! hb
    exact no_prime_triple hb.1 hb.2 hp
  have h1 : n < 26139960 ∨ 26140323 < n := by
    by_contra! hb
    exact block26139960 hb.1 hb.2 hp
  have h2 : n < 26140325 ∨ 26140426 < n := by
    by_contra! hb
    exact block26140325 hb.1 hb.2 hp
  have h3 : n < 26140428 ∨ 26140867 < n := by
    by_contra! hb
    exact block26140428 hb.1 hb.2 hp
  have h4 : n < 26140868 ∨ 26141307 < n := by
    by_contra! hb
    exact block26140868 hb.1 hb.2 hp
  have h5 : n < 26141308 ∨ 26141747 < n := by
    by_contra! hb
    exact block26141308 hb.1 hb.2 hp
  have h6 : n < 26141748 ∨ 26141790 < n := by
    by_contra! hb
    exact block26141748 hb.1 hb.2 hp
  have h7 : n ≠ 26141791 := by
    intro hn
    have he : n-1=26141790 := by omega
    exact divisor_26141791.not_prime (he ▸ hp.1)
  have h8 : n ≠ 26140427 := by
    intro hn
    exact divisor_26140427.not_prime (hn ▸ hp.2.1)
  omega

#print axioms frontier_candidates
end ThabitFrontier
