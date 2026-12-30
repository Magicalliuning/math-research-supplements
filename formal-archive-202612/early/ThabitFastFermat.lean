import ThabitPrefixFermat

/-! Repeated modular squaring for candidates of the shape `3 * 2^k - 1`.
Writing `x = h * 2^k + l` replaces a division by the full modulus by
one division of `h` by three. -/
namespace ThabitFastFermat

private def fold (k x : ℕ) : ℕ :=
  let h := x >>> k
  (x &&& (2^k-1)) + h/3 + ((h%3) <<< k)

private theorem fold_eq (k x : ℕ) : fold k x ≡ x [MOD 3*2^k-1] := by
  let T := (2:ℕ)^k
  let N := 3*T-1
  let h := x/T
  let l := x%T
  have tpos : 0 < T := Nat.two_pow_pos _
  have rep : l+T*h=x := Nat.mod_add_div x T
  have parts := Nat.mod_add_div h 3
  have eqN : N+1=3*T := by dsimp [N]; omega
  have mix : l+h/3+(h%3)*T+N*(h/3)=x := by
    calc l+h/3+(h%3)*T+N*(h/3) = l+(h%3)*T+(N+1)*(h/3) := by ring
         _ = l+T*(h%3+3*(h/3)) := by rw [eqN]; ring
         _ = x := by rw [parts,rep]
  simp only [fold,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]
  change l+h/3+(h%3)*T ≡ x [MOD N]
  conv_rhs => rw [←mix]
  exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)

private def run (k : ℕ) : ℕ → ℕ
  | 0 => 8
  | j+1 => let v := run k j; let y := fold k (v*v); let N := 3*2^k-1
           if N ≤ y then y-N else y

private theorem run_eq (k j : ℕ) : run k j ≡ 8^(2^j) [MOD 3*2^k-1] := by
  let N := 3*2^k-1
  induction j with
  | zero => simp only [run,pow_zero,pow_one]; rfl
  | succ j ih =>
    let v := run k j
    let y := fold k (v*v)
    have sq := (fold_eq k (v*v)).trans (ih.mul ih)
    have e : 8^(2^(j+1))=(8^(2^j):ℕ)*(8^(2^j)) := by rw [pow_succ 2,pow_mul,pow_two]
    rw [e]
    change (if N ≤ y then y-N else y) ≡ _ [MOD N]
    split_ifs with hy
    · have sub : y-N ≡ y [MOD N] := by
        have h : y-N ≡ (y-N)+N [MOD N] := Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)
        simpa only [Nat.sub_add_cancel hy] using h
      exact sub.trans sq
    · exact sq

def passes (k : ℕ) := run k k % (3*2^k-1) == 4 % (3*2^k-1)

theorem composite {k : ℕ} (h : passes k=false) : ¬(ThabitNumber.thabitNumber k).Prime := by
  intro hp
  let N := 3*2^k-1
  let _ : Fact N.Prime := ⟨hp⟩
  have eqN : N+1=3*2^k := by dsimp [N]; have := Nat.two_pow_pos k; omega
  have fm : 8^(2^k) ≡ 4 [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [show (8:ZMod N)=(2:ZMod N)^3 by norm_num,←pow_mul,←eqN,pow_succ,ZMod.pow_card]; norm_num
  have yes : passes k=true := beq_iff_eq.mpr ((run_eq k k).trans fm)
  simp [h] at yes

#print axioms composite
end ThabitFastFermat
