import ThabitIntervalSieve

/-! Checkpoints for repeated squaring modulo `3 * 2^k - 1`. The stored residue
represents one third of the usual Fermat residue, so each step uses a shift and
an addition in place of a division by three. -/
namespace ThabitFermatCheckpoint

abbrev modulus (k : ℕ) := 3 * 2^k - 1

def step (k mask m x : ℕ) : ℕ :=
  let sq := x*x
  (3*(sq &&& mask) + (sq >>> k)) % m

def iterate (k mask m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => step k mask m (iterate k mask m j x)

def block (k size x : ℕ) := iterate k (2^k-1) (modulus k) size x

private theorem step_eq (k x : ℕ) :
    step k (2^k-1) (modulus k) x ≡ 3*(x*x) [MOD modulus k] := by
  let T := (2:ℕ)^k
  let lo := x*x%T
  let hi := x*x/T
  have parts : lo+T*hi=x*x := Nat.mod_add_div ..
  have pos : 0<T := Nat.two_pow_pos k
  have hm : modulus k+1=3*T := by dsimp [modulus,T]; omega
  have eq : 3*lo+hi+modulus k*hi=3*(x*x) := by
    rw [←parts]; calc
      3*lo+hi+modulus k*hi = 3*lo+(modulus k+1)*hi := by ring
      _ = _ := by rw [hm]; ring
  simp only [step,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  apply (Nat.mod_modEq ..).trans
  change 3*lo+hi ≡ 3*(x*x) [MOD modulus k]
  conv_rhs => rw [←eq]
  exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)

structure Represents (k t x : ℕ) : Prop where
  congr : 3*x ≡ 8^(2^t) [MOD modulus k]

theorem start (k : ℕ) : Represents k 0 (2*2^k+2) := by
  have pos := Nat.two_pow_pos k
  have eq : 3*(2*2^k+2) = 8+modulus k*2 := by unfold modulus; omega
  constructor
  rw [eq,pow_zero,pow_one]
  exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm

theorem advance {k t x y size : ℕ} (prev : Represents k t x) (h : block k size x = y) :
    Represents k (t+size) y := by
  subst y; induction size with
  | zero => exact prev
  | succ j ih =>
    constructor
    let z := block k j x
    change 3 * step k (2^k-1) (modulus k) z ≡ 8^(2^(t+(j+1))) [MOD modulus k]
    apply ((step_eq k z).mul_left 3).trans
    have zpow : 3*z ≡ 8^(2^(t+j)) [MOD modulus k] := ih.congr
    rw [show t+(j+1)=(t+j)+1 by omega, pow_succ 2, pow_mul, pow_two,
      show 3*(3*(z*z))=(3*z)*(3*z) by ring]
    exact zpow.mul zpow

theorem composite {k x : ℕ} (repr : Represents k k x) (fail : 3*x % modulus k ≠ 4 % modulus k) :
    ¬ (ThabitNumber.thabitNumber k).Prime := by
  intro hp
  let N := modulus k
  let _ : Fact N.Prime := ⟨hp⟩
  have eqN : N+1=3*2^k := by dsimp [N,modulus]; have := Nat.two_pow_pos k; omega
  have fm : 8^(2^k) ≡ 4 [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [show (8:ZMod N)=(2:ZMod N)^3 by norm_num,←pow_mul,←eqN,pow_succ,ZMod.pow_card]; norm_num
  exact fail (Nat.ModEq.trans repr.congr fm)

#print axioms composite
#print axioms advance
end ThabitFermatCheckpoint
