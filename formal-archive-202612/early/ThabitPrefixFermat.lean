import ThabitPrefixDivisors

/-! Fermat compositeness witnesses for the four remaining exponents through 32,768. -/
namespace ThabitPrefixFermat
open ThabitNumber (thabitNumber)

private def step (N a : ℕ) : ℕ → ℕ
  | 0 => a % N
  | i+1 => (step N a i)^2 % N

private theorem step_spec (N a k : ℕ) : (step N a k : ZMod N) = (a : ZMod N) ^ (2^k) := by
  induction k with
  | zero => simp [step]
  | succ k ih => rw [step, ZMod.natCast_mod, Nat.cast_pow, ih, ←pow_mul, ←pow_succ]

private def fermat (a k : ℕ) : Bool :=
  let d := a*2^k-1
  step d (2^a) k % d == 4 % d

private theorem fermat_of_prime {a k : ℕ} (ha : 0<a) (hp : (a*2^k-1).Prime) : fermat a k := by
  let d := a*2^k-1
  let _ : Fact d.Prime := ⟨hp⟩
  have he : a*2^k = d+1 := by dsimp [d]; have := Nat.mul_pos ha (Nat.two_pow_pos k); omega
  have h : (step d (2^a) k : ZMod d) = (4:ℕ) := by
    rw [step_spec, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, he, pow_succ, ZMod.pow_card]
    norm_num
  exact beq_iff_eq.mpr ((ZMod.natCast_eq_natCast_iff ..).mp h)

private theorem composite {e : ℕ} (hf : fermat 3 e = false) : ¬(thabitNumber e).Prime := by
  intro hp
  have := fermat_of_prime (a:=3) (k:=e) (by decide) hp
  simp [hf] at this

set_option exponentiation.threshold 66000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem composite_19834 : ¬(thabitNumber 19834).Prime :=
  composite (e:=19834) (by decide +kernel)

#print axioms composite_19834

set_option exponentiation.threshold 66000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem composite_22066 : ¬(thabitNumber 22066).Prime :=
  composite (e:=22066) (by decide +kernel)

#print axioms composite_22066

set_option exponentiation.threshold 66000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem composite_27666 : ¬(thabitNumber 27666).Prime :=
  composite (e:=27666) (by decide +kernel)

#print axioms composite_27666

set_option exponentiation.threshold 66000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem composite_28266 : ¬(thabitNumber 28266).Prime :=
  composite (e:=28266) (by decide +kernel)

#print axioms composite_28266

/-- Complete exclusion through exponent 32,768 for the exact upstream triple. -/
theorem witness_gt_32768 {n : ℕ} (hn : 7<n)
    (hp : (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (9*2^(2*n-1)-1).Prime) :
    32768<n := by
  by_contra! hu
  have h := ThabitPrefixDivisors.prefix_candidates hn hu hp
  simp only [ThabitPrefixDivisors.remaining,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact composite_19834 hp.1
  · exact composite_22066 hp.1
  · exact composite_27666 hp.1
  · exact composite_28266 hp.1

#print axioms witness_gt_32768
end ThabitPrefixFermat
