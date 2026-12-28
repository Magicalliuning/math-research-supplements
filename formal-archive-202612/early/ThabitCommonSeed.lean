import ThabitSmallSeeds

/-! A single Lucas trace with initial value 957 for two progressions of exponents. -/
namespace ThabitCommonSeed
open scoped NumberTheorySymbols
open ThabitLucas (third traceTest)
open ThabitNumber (thabitNumber)

private def period : ℕ := 19380
private def modulus : ℕ := 4*955*959

set_option exponentiation.threshold 20000 in
set_option maxRecDepth 4096 in
private theorem periodic (e j : ℕ) (he : 2≤e) : 2^(e+period*j) ≡ 2^e [MOD modulus] := by
  have step : 2^(e+period) ≡ 2^e [MOD modulus] := by
    have base : (2:ℕ)^(2+period) ≡ 2^2 [MOD modulus] := by decide +kernel
    have h := base.mul_right (2^(e-2)); rw [←pow_add,←pow_add] at h
    convert h using 1 <;> congr 1 <;> omega
  induction j with
  | zero => exact (by simpa only [Nat.mul_zero,Nat.add_zero] using (Nat.ModEq.refl (2^e) : 2^e ≡ 2^e [MOD modulus]))
  | succ j ih =>
    have h := ih.mul_right (2^period); rw [←pow_add,←pow_add] at h
    simpa only [Nat.mul_succ,←Nat.add_assoc] using h.trans step

private theorem member (c e j : ℕ) (hc : 0<c) (he : 2≤e) :
    c*2^(e+period*j)-1 ≡ c*2^e-1 [MOD modulus] := by
  apply Nat.ModEq.add_right_cancel' 1
  simpa only [Nat.sub_add_cancel (Nat.mul_pos hc (Nat.two_pow_pos _))] using (periodic e j he).mul_left c

private abbrev good (M : ℕ) :=
  J(959 | M % 3836) = -1 ∧ J(955 | M % 3820) = 1

private theorem lift {N M : ℕ} (h : N ≡ M [MOD modulus]) (odd : Odd N) (cert : good M) :
    ThabitSmallSeeds.Admissible 957 N := by
  have plus := h.of_dvd (by decide : 3836 ∣ modulus)
  have minus := h.of_dvd (by decide : 3820 ∣ modulus)
  change J(959 | N)= -1 ∧ J(955 | N)=1
  rw [jacobiSym.mod_right 959 odd,jacobiSym.mod_right 955 odd]
  change J(959 | N%3836)= -1 ∧ J(955 | N%3820)=1
  rw [(show N%3836=M%3836 from plus),(show N%3820=M%3820 from minus)]
  exact cert

private def row (b : ℕ) := good (thabitNumber (b-1)) ∧ good (thabitNumber b) ∧ good (third b)

set_option exponentiation.threshold 40000 in
private theorem firstRow : row 15719 := by unfold row; decide +kernel
set_option exponentiation.threshold 40000 in
private theorem secondRow : row 16084 := by unfold row; decide +kernel

/-- These two entire progressions include the two remaining frontier indices. -/
theorem all_admissible {n : ℕ} (cls : n%19380=15719 ∨ n%19380=16084) :
    ThabitSmallSeeds.Admissible 957 (thabitNumber (n-1)) ∧
    ThabitSmallSeeds.Admissible 957 (thabitNumber n) ∧ ThabitSmallSeeds.Admissible 957 (third n) := by
  let b:=n%19380
  let j:=n/19380
  have b5 : 5≤b := by dsimp [b]; omega
  have travel : n=b+19380*j := by dsimp [b,j]; omega
  have a := member 3 (b-1) j (by decide) (by omega)
  have c := member 3 b j (by decide) (by omega)
  have d := member 9 (2*b-1) (2*j) (by decide) (by omega)
  rw [show b-1+period*j=n-1 by dsimp [period]; omega] at a
  rw [show b+period*j=n by exact travel.symm] at c
  rw [show 2*b-1+period*(2*j)=2*n-1 by dsimp [period]; omega] at d
  have r : row b := by rcases cls with h | h <;> dsimp [b] <;> rw [h]; exact firstRow; exact secondRow
  refine ⟨lift a ?_ r.1,lift c ?_ r.2.1,lift d ?_ r.2.2⟩ <;>
    exact (ThabitLucas.lucas_shape_bounds (by omega) (by decide) (by decide) rfl).2.1

/-- All three prime conditions are zero tests on one integer sequence. -/
theorem triple_iff {n : ℕ} (cls : n%19380=15719 ∨ n%19380=16084) :
    ((thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (third n).Prime) ↔
    (thabitNumber (n-1):ℤ) ∣ traceTest (n-1) (957:ℤ) ∧
    (thabitNumber n:ℤ) ∣ traceTest n (957:ℤ) ∧ (third n:ℤ) ∣ traceTest (2*n-1) (957:ℤ) := by
  obtain ⟨a,c,d⟩ := all_admissible cls
  have iff_mod {M k : ℕ} : traceTest k (957:ZMod M)=0 ↔ (M:ℤ) ∣ traceTest k (957:ℤ) := by
    have h := ThabitLucas.map_traceTest (Int.castRingHom (ZMod M)) k (957:ℤ)
    change ((traceTest k (957:ℤ):ℤ):ZMod M)=traceTest k ((957:ℤ):ZMod M) at h
    norm_num only [Int.cast_ofNat] at h; rw [←h,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have th {e : ℕ} (he : 4≤e) (h : ThabitSmallSeeds.Admissible 957 (thabitNumber e)) :
      (thabitNumber e).Prime ↔ (thabitNumber e:ℤ) ∣ traceTest e (957:ℤ) := by
    obtain ⟨l,o,b⟩ := ThabitLucas.lucas_shape_bounds he (by decide : 1≤3) (by decide : 3≤9) (N:=thabitNumber e) rfl
    exact (Iff.intro (fun p => ThabitLucas.zero_of_prime_three p rfl (by omega) h.1 h.2)
      (ThabitLucas.prime_of_zero l o (by omega) b)).trans iff_mod
  rw [th (by omega) a,th (by omega) c]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  obtain ⟨l,o,b⟩ := ThabitLucas.lucas_shape_bounds (by omega : 4≤2*n-1) (by decide : 1≤9) (by decide : 9≤9) (N:=third n) rfl
  exact (Iff.intro (fun p => ThabitLucas.zero_of_prime p rfl (by omega) d.1 d.2)
    (ThabitLucas.prime_of_zero l o (by omega) b)).trans iff_mod

theorem frontier_classes : 26139959%19380=15719 ∧ 26140324%19380=16084 := by decide
#print axioms triple_iff
end ThabitCommonSeed
