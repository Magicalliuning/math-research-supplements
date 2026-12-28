import ThabitSmallSeeds
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! One terminal Lucas residue for the two consecutive primes at even exponents. -/
namespace ThabitEvenTrace
open ThabitNumber (thabitNumber)
open ThabitLucas (traceTest)

private theorem crt_square (p : ℕ) (x : ℤ) :
    ((p:ℤ) ∣ x ∧ (2*(p:ℤ)+1) ∣ x^2-2) ↔
    x^2-2 ≡ 8*(p:ℤ)^2-2 [ZMOD (p:ℤ)^2*(2*p+1)] := by
  have cop : p.Coprime (2*p+1) := by simp [Nat.coprime_add_iff_right]
  have c : ((p:ℤ)^2).natAbs.Coprime (2*(p:ℤ)+1).natAbs := by
    have l : ((p:ℤ)^2).natAbs=p^2 := by simp
    have eq : 2*(p:ℤ)+1=((2*p+1:ℕ):ℤ) := by push_cast; rfl
    rw [l,eq,Int.natAbs_natCast]; exact cop.pow_left 2
  have left : 8*(p:ℤ)^2-2 ≡ -2 [ZMOD (p:ℤ)^2] := by
    apply Int.modEq_iff_dvd.mpr; refine ⟨-8,?_⟩; ring
  have right : 8*(p:ℤ)^2-2 ≡ 0 [ZMOD 2*(p:ℤ)+1] := by
    apply Int.modEq_zero_iff_dvd.mpr; refine ⟨4*p-2,?_⟩; ring
  rw [←Int.modEq_and_modEq_iff_modEq_mul c]
  have square : x^2-2 ≡ -2 [ZMOD (p:ℤ)^2] ↔ (p:ℤ) ∣ x := by
    rw [Int.modEq_iff_dvd,show -(2:ℤ)-(x^2-2)= -(x^2) by ring,dvd_neg]
    exact UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide)
  exact ⟨fun ⟨h,k⟩ => ⟨(square.mpr h).trans left.symm,k.modEq_zero_int.trans right.symm⟩,
    fun ⟨h,k⟩ => ⟨square.mp (h.trans left),Int.modEq_zero_iff_dvd.mp (k.trans right)⟩⟩

private theorem zero_iff (k M s : ℕ) : traceTest k (s:ZMod M)=0 ↔ (M:ℤ) ∣ traceTest k (s:ℤ) := by
  have map := ThabitLucas.map_traceTest (Int.castRingHom (ZMod M)) k (s:ℤ)
  change ((traceTest k (s:ℤ):ℤ):ZMod M)=traceTest k ((s:ℤ):ZMod M) at map
  rw [Int.cast_natCast] at map
  rw [←map,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Any shared admissible seed turns the two zero tests into one terminal residue. -/
theorem pair_iff_of_admissible {n s : ℕ} (hn : 9≤n)
    (a : ThabitSmallSeeds.Admissible s (thabitNumber (n-1)))
    (b : ThabitSmallSeeds.Admissible s (thabitNumber n)) :
    let p := thabitNumber (n-1)
    let q := thabitNumber n
    (p.Prime ∧ q.Prime) ↔ traceTest n (s:ℤ) ≡ 8*(p:ℤ)^2-2 [ZMOD (p:ℤ)^2*q] := by
  let p := thabitNumber (n-1)
  let q := thabitNumber n
  have criterion {e : ℕ} (he : 4≤e) (hc : ThabitSmallSeeds.Admissible s (thabitNumber e)) :
      (thabitNumber e).Prime ↔ ((thabitNumber e:ℕ):ℤ) ∣ traceTest e (s:ℤ) := by
    obtain ⟨hl,ho,hb⟩ := ThabitLucas.lucas_shape_bounds he (by decide : 1≤3) (by decide : 3≤9) (N:=thabitNumber e) rfl
    exact (Iff.intro (fun h => ThabitLucas.zero_of_prime_three h rfl (by omega) hc.1 hc.2)
      (ThabitLucas.prime_of_zero hl ho (by omega) hb)).trans (zero_iff ..)
  have qeq : q=2*p+1 := by
    dsimp [q,p,thabitNumber]; have pow := Nat.two_pow_pos (n-1)
    conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    omega
  have step : traceTest n (s:ℤ)=(traceTest (n-1) (s:ℤ))^2-2 := by
    unfold traceTest; rw [show n-2=((n-1)-2)+1 by omega,ThabitLucas.doubleTrace]
  change (p.Prime ∧ q.Prime) ↔ _
  have first : p.Prime ↔ (p:ℤ) ∣ traceTest (n-1) (s:ℤ) := criterion (by omega) a
  have second : q.Prime ↔ (q:ℤ) ∣ traceTest n (s:ℤ) := criterion (by omega) b
  change (p.Prime ∧ q.Prime) ↔ traceTest n (s:ℤ) ≡ 8*(p:ℤ)^2-2 [ZMOD (p:ℤ)^2*q]
  rw [first,second,step,qeq]; push_cast; exact crt_square p _

/-- For the even admissible exponents the whole first pair is certified by one
prescribed residue of the later trace, with no prior primality assumption. -/
theorem pair_iff {n : ℕ} (hn : 9≤n) (h3 : n%3≠0) (h4 : n%4=0) :
    let p := thabitNumber (n-1)
    let q := thabitNumber n
    (p.Prime ∧ q.Prime) ↔ traceTest n (3:ℤ) ≡ 8*(p:ℤ)^2-2 [ZMOD (p:ℤ)^2*q] := by
  let p := thabitNumber (n-1)
  let q := thabitNumber n
  have char := ThabitSmallSeeds.characters hn h3 (Or.inl h4)
  have sf := (ThabitSmallSeeds.shared_three (n:=n) (Or.inl h4)).1 (by omega)
  rw [sf] at char
  exact pair_iff_of_admissible hn char.1 char.2.1

#print axioms pair_iff
end ThabitEvenTrace
