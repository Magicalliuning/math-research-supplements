import RotatePrime

namespace HalfRuns
namespace Cyclic

theorem exponent_mod {t d m : ℕ} (he : 2*m ∣ 3^d-1) :
    3^t ≡ 3^(t%d) [MOD m] := by
  have hv := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left m 2).trans he)
  have h2 : 3^d ≡ 1 [MOD m] := by
    have hp : 1≤3^d := Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.sub_add_cancel hp,zero_add] using hv.add_right 1
  have h := (h2.pow (t/d)).mul_left (3^(t%d))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at h
  exact h

def test (z c : ℕ) : ℤ := ((z:ℤ)+1)*(c*((z:ℤ)+1)-9*(z:ℤ)^2)

theorem necessary {z c x m : ℕ} (h : (z+1)*x^2+9*z^2 ≡ c*(z+1) [MOD m]) :
    0≤jacobiSym (test z c) m := by
  have h1 := Int.natCast_modEq_iff.mpr h
  rw [Int.modEq_iff_dvd] at h1
  obtain ⟨a,ha⟩ := h1
  push_cast at ha
  have he : ((z:ℤ)+1)^2*x^2 ≡ test z c [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨a*((z:ℤ)+1),?_⟩
    unfold test
    linear_combination ((z:ℤ)+1)*ha
  rw [← mul_pow] at he
  rw [← jacobiSym.mod_left' (b:=m) he,jacobiSym.pow_left]
  exact sq_nonneg _

/-- A single negative-symbol certificate, with no primality hypothesis
on the moving modulus. A whole residue class of exponent pairs is excluded. -/
theorem exclude {t u x y d i m c v : ℕ} (hp : Pair t u x y)
    (hd : d ∣ u) (ht : t%d=i)
    (hm : 2*m ∣ 3^d-1) (hc : c=3 ∨ c=4)
    (hv : test (3^i) c % m=v) (hj : jacobiSym v m= -1) : False := by
  have h := exponent_mod (t:=t) hm
  rw [ht] at h
  obtain ⟨hx,hy⟩ := clear hp (r_divisor hd hm) h
  have h0 : 0≤jacobiSym (test (3^i) c) m := by
    rcases hc with rfl|rfl
    · exact necessary hx
    · exact necessary hy
  rw [jacobiSym.mod_left,hv,hj] at h0
  omega

end Cyclic
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cyclic.exponent_mod
#print axioms HalfRuns.Cyclic.necessary
#print axioms HalfRuns.Cyclic.exclude
