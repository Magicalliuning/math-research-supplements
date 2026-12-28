import ThabitMersenneOrderGap

/-! Small integer relations verify the absence of a prescribed order without
constructing either the target integer or the entire Mersenne number. -/
namespace ThabitOrderRelation

private theorem scale {a e d : ℕ} (pos : 0 < a) (hit : d ∣ a*2^e-1) (v : ℕ) :
    a^v*2^(e*v) ≡ 1 [MOD d] := by
  have base := ((Nat.modEq_iff_dvd' (Nat.mul_pos pos (Nat.two_pow_pos e))).mpr hit).symm
  change a*2^e ≡ 1 [MOD d] at base
  simpa only [mul_pow,pow_mul,one_pow] using base.pow v

private theorem reduce_exp {j x y d : ℕ} (ret : 2^j≡1 [MOD d]) (h : x≡y [MOD j]) : 2^x≡2^y [MOD d] := by
  have reduce (z : ℕ) : 2^z≡2^(z%j) [MOD d] := by
    have r := (ret.pow (z/j)).mul_left (2^(z%j))
    simpa only [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] using r
  exact (reduce x).trans ((show x%j=y%j from h) ▸ (reduce y).symm)

theorem positive {a e d j t v : ℕ} (ha : 0 < a) (hit : d ∣ a*2^e-1) (ret : 2^j≡1 [MOD d]) (rel : t≡e*v [MOD j]) :
    d ∣ 2^t*a^v-1 := by
  have one := ((reduce_exp ret rel).mul_left (a^v)).trans (scale ha hit v)
  simpa only [Nat.mul_comm (a^v) _] using one.symm.dvd'

theorem negative {a e d j t v : ℕ} (ha : 0 < a) (hit : d ∣ a*2^e-1) (ret : 2^j≡1 [MOD d]) (rel : t+e*v≡0 [MOD j]) :
    2^t ≡ a^v [MOD d] := calc
  _ ≡ (a^v*2^(e*v))*2^t [MOD d] := by simpa only [one_mul] using (scale ha hit v).symm.mul_right (2^t)
  _ = a^v*2^(t+e*v) := by rw [pow_add]; ring
  _ ≡ _ [MOD d] := by simpa only [pow_zero,mul_one] using (reduce_exp ret rel).mul_left (a^v)

#print axioms positive
#print axioms negative
end ThabitOrderRelation
