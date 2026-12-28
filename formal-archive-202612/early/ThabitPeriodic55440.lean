import ThabitPrefix66346

/-! An unconditional upper bound for the number of possible simultaneous
prime exponents. The modulus is the product of twenty odd primes whose
multiplicative orders for base two divide 55,440. -/
namespace ThabitPeriodic55440
open ThabitIntervalSieve (Triple)

private def M : ℕ := 1161748483186102890345392893897275991329485

private def test (x : ℕ) :=
  (3*x+M-1).gcd M == 1 && (6*x+M-1).gcd M == 1 && (18*x^2+M-1).gcd M == 1

private def allow (e : ℕ) : Bool := test (2^e%M)

/-- Residues are indexed by `n-1` to avoid division by two in the sieve. -/
def residues : Finset ℕ := (Finset.range 55440).filter (fun e => allow e = true)

set_option exponentiation.threshold 60000

private theorem necessary {n : ℕ} (hn : 7<n) (hp : Triple n) : (n-1)%55440 ∈ residues := by
  let e := n-1
  let t := (2:ℕ)^e
  have low := ThabitPrefix66346.witness_gt_66346 hn hp
  have gt : M<t := lt_of_lt_of_le (by decide : M<(2:ℕ)^140)
    (Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega : 140≤e))
  have hpos := Nat.two_pow_pos e
  have p1 : ThabitNumber.thabitNumber (n-1) = 3*t-1 := rfl
  have p2 : ThabitNumber.thabitNumber n = 6*t-1 := by
    unfold ThabitNumber.thabitNumber
    rw [show n=e+1 by dsimp [e]; omega,pow_succ]; dsimp [t]; congr 1; ring
  have p3 : 9*2^(2*n-1)-1=18*t^2-1 := by
    rw [show 2*n-1=e*2+1 by dsimp [e]; omega,pow_succ,pow_mul]; dsimp [t]; congr 1; ring
  have C {u : ℕ} (prime : u.Prime) (bound : M<u) : u.gcd M=1 :=
    prime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt bound) (Nat.le_of_dvd (by decide : 0<M) h))
  have P := C hp.1 (by rw [p1]; omega)
  have Q := C hp.2.1 (by rw [p2]; omega)
  have R := C hp.2.2 (by rw [p3]; have := Nat.le_mul_self t; rw [←pow_two] at this; omega)
  rw [p1] at P; rw [p2] at Q; rw [p3] at R
  have periodic : t ≡ 2^(e%55440) [MOD M] := by
    dsimp [t]; conv_lhs => rw [← Nat.mod_add_div e 55440,pow_add,pow_mul]
    simpa using (((show 2^55440 ≡ 1 [MOD M] by decide +kernel).pow (e/55440)).mul_left (2^(e%55440)))
  let x := 2^(e%55440)%M
  have X : x ≡ t [MOD M] := (Nat.mod_modEq ..).trans periodic.symm
  have eq {a b : ℕ} (h : a ≡ b [MOD M]) (bpos : 0<b) :
      (a+M-1).gcd M = (b-1).gcd M := by
    apply Nat.ModEq.gcd_eq; apply Nat.ModEq.add_right_cancel' 1
    have apos : 1 ≤ a+M := (show 1≤M by decide).trans (Nat.le_add_left M a)
    rw [Nat.sub_add_cancel apos,Nat.sub_add_cancel bpos]
    exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl a)).symm.trans h
  apply Finset.mem_filter.mpr; refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  change test x=true; simp only [test,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨(eq (X.mul_left 3) (by dsimp [t]; positivity)).trans P,
    (eq (X.mul_left 6) (by dsimp [t]; positivity)).trans Q⟩,
    (eq ((X.pow 2).mul_left 18) (by dsimp [t]; positivity)).trans R⟩

set_option maxRecDepth 210000
set_option maxHeartbeats 20000000

/-- Exactly 3,649 residue classes out of 55,440 survive the selected primes. -/
theorem residues_card : residues.card = 3649 := by
  unfold residues; rw [←List.toFinset_range,List.nodup_range.card_eq_countP]
  decide +kernel

theorem residue_obstruction {n : ℕ} (hn : 7<n) (hp : Triple n) : (n-1)%55440 ∈ residues :=
  necessary hn hp

#print axioms residues_card
#print axioms residue_obstruction
end ThabitPeriodic55440
