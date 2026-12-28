import ThabitThirdFactor

/-! Test a lower bound for the order of two modulo `a*2^t-1` by checking one
small-coefficient residue for each block of `t` possible order exponents. -/
namespace ThabitCoefficientPeriods

private def avoid (a M t y : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (y≥2^t || 2^y.log2 != y) && avoid a M t ((a*y)%M) k

def certify (a t B : ℕ) : Bool :=
  let M := a*2^t-1
  avoid a M t (a%M) (B/t)

private theorem no_power {a M t y k : ℕ} (red : y<M) (h : avoid a M t y k=true) :
    ∀ j<k, ∀ r<t, (a^j*y)%M≠2^r := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    simp only [avoid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    intro j hj r hr eq
    cases j with
    | zero =>
      -- Only the initial residue is used in reduced form.
      simp only [pow_zero,one_mul] at eq
      rw [Nat.mod_eq_of_lt red] at eq
      rcases h.1 with high|bad
      · have := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hr; omega
      · rw [eq,Nat.log2_two_pow] at bad; exact bad rfl
    | succ j =>
      apply ih (Nat.mod_lt _ (by omega)) h.2 j (by omega) r hr
      simpa only [Nat.mul_mod_mod,pow_succ,Nat.mul_assoc] using eq

/-- A true certificate rules out every positive return through `B`. -/
theorem sound {a t B l : ℕ} (ha : 3≤a) (ht : 0<t) (cert : certify a t B=true)
    (hl : 0<l) (h : 2^l≡1 [MOD a*2^t-1]) : B<l := by
  let M := a*2^t-1
  let q := l/t
  let r := l%t
  have split : t*q+r=l := Nat.div_add_mod ..
  have rem : r<t := Nat.mod_lt l ht
  have width := Nat.mul_le_mul_right (2^t) ha
  have tp := Nat.two_pow_pos t
  have m : 2^t<M := by dsimp [M]; omega
  have rz : 2^r<M := lt_trans (Nat.pow_lt_pow_right (by decide) rem) m
  have base : a*2^t≡1 [MOD M] := Nat.modEq_sub (Nat.mul_pos (by omega) tp)
  have forward : 2^r≡a^q [MOD M] := calc
    2^r ≡ (a*2^t)^q*2^r [MOD M] := by simpa using (base.pow q).symm.mul_right (2^r)
    _ = a^q*2^l := by rw [←split,pow_add,pow_mul,mul_pow]; ring
    _ ≡ a^q [MOD M] := by simpa using h.mul_left (a^q)
  by_contra! le
  have qp : 0<q := by
    apply Nat.pos_of_ne_zero
    intro q0
    rw [q0,pow_zero] at forward
    have one : 2^r=1 := forward.eq_of_lt_of_lt rz (by omega)
    have := Nat.pow_lt_pow_right (a:=(2:ℕ)) (by decide) (show 0<r by simp [q0] at split; omega)
    simp [one] at this
  have j : q-1<B/t := by
    have hq : q≤B/t := Nat.div_le_div_right le
    exact lt_of_lt_of_le (Nat.sub_lt qp (by decide)) hq
  have p := no_power (Nat.mod_lt a (show 0<M by omega)) cert (q-1) j r rem
  apply p
  change 2^r%M=a^q%M at forward
  rw [Nat.mod_eq_of_lt rz] at forward
  rw [Nat.mul_mod_mod,←pow_succ,show q-1+1=q by omega]; exact forward.symm

#print axioms sound
end ThabitCoefficientPeriods
