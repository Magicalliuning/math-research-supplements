import ThabitBoundary3Through5012287
import ThabitTransferClasses
import Mathlib.Tactic.ReduceModChar

/-! A Pollard p−1 factor of the third term at 5011204, its exact period,
and the resulting two candidates in the full checked interval. -/
namespace ThabitBoundaryFactor5011204
open ThabitIntervalSieve (Triple)
open ThabitPrimeSieve (third)
open ThabitNumber (thabitNumber)
private abbrev P := 1431239090657
private abbrev T := 357809772664

theorem proper : 1 < P ∧ P < third 5011204 ∧ P ∣ third 5011204 :=
  ThabitThirdWideFactor.proper (bits:=24) (width:=41) (by decide +kernel)

private theorem period : orderOf (4 : ZMod P) = T := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · change (4:ZMod 1431239090657)^357809772664 = 1; reduce_mod_char
  · intro q pr dv
    have mem := (Nat.mem_primeFactorsList (by decide : T≠0)).mpr ⟨pr,dv⟩
    rw [show T.primeFactorsList = [2,2,2,103,9871,43991] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> change (4:ZMod 1431239090657)^(357809772664/_)≠1 <;> reduce_mod_char <;> decide

theorem hits {n : ℕ} (hn : 0<n) : P ∣ third n ↔ n ≡ 5011204 [MOD T] :=
  ThabitThirdResidueClass.exact_class (by decide) hn proper.2.2 period (by decide)

theorem excluded {n : ℕ} (hn : 0<n) (h : n ≡ 5011204 [MOD T]) : ¬Triple n := by
  have r : n%T=5011204 := h
  have le := Nat.mod_le n T
  have s := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 41≤2*n-1 by omega)
  exact fun hp => Nat.not_prime_of_dvd_of_lt ((hits hn).mpr h) proper.1 (by change 1431239090657<9*2^(2*n-1)-1; norm_num at s; omega) hp.2.2

theorem candidates {n : ℕ} (lo : 5000000 ≤ n) (hi : n ≤ 5012287) (hp : Triple n) : n=5007491 ∨ n=5010191 := by
  have m := ThabitBoundary3Through5012287.candidates lo hi hp
  simp only [ThabitBoundary3Through5012287.remaining,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with h | h | rfl
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (excluded (by decide) (Nat.ModEq.refl _) hp)

theorem window_iff : (∃ n, 5000000≤n ∧ n≤5012287 ∧ Triple n) ↔ Triple 5007491 ∨ Triple 5010191 := by
  constructor
  · rintro ⟨n,lo,hi,h⟩
    rcases candidates lo hi h with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨_,by decide,by decide,h⟩
    · exact ⟨_,by decide,by decide,h⟩

#print axioms proper
#print axioms hits
#print axioms excluded
#print axioms window_iff
end ThabitBoundaryFactor5011204
