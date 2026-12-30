import ThabitPrimePowerClasses

/-! All powers of the prime 21370498439 in each of its two known factor
progressions, with explicit positions for the square. -/
namespace ThabitLift385480
open ThabitPrimeSieve (third)
open ThabitNumber (thabitNumber)
private abbrev P := 21370498439
private abbrev T := 10685249219
private abbrev L := 5343010089

private theorem prime : Nat.Prime P := by
  apply lucas_primality _ (11 : ZMod 21370498439)
  · change (11:ZMod 21370498439)^21370498438=1; reduce_mod_char
  · intro q pr dv
    have mem := (Nat.mem_primeFactorsList (by decide : (21370498438:ℕ)≠0)).mpr ⟨pr,dv⟩
    rw [show (21370498438:ℕ).primeFactorsList=[2,23,464576053] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private instance : Fact (Nat.Prime P) := ⟨prime⟩

private theorem residue {a e bits v m : ℕ} (size : e < 2^bits)
    (test : a*ThabitArchivedSieve.pow2Mod m bits e ≡ v [MOD m]) : a*2^e ≡ v [MOD m] :=
  ((ThabitThirdFactor.pow2Mod_spec m bits e size).symm.mul_left a).trans test

private theorem simple {e bits r : ℕ} (size : e < 2^bits)
    (test : ThabitArchivedSieve.pow2Mod (P^2) bits e ≡ r [MOD P^2]) (first : r ≡ 1 [MOD P])
    (second : ¬r ≡ 1 [MOD P^2]) : 2^e ≡ 1 [MOD P] ∧ ¬P^2 ∣ 2^e-1 := by
  have eq := (ThabitThirdFactor.pow2Mod_spec (P^2) bits e size).symm.trans test
  refine ⟨(eq.of_dvd (dvd_pow_self P (by decide : 2≠0))).trans first,?_⟩
  exact fun d => second (eq.symm.trans (((Nat.modEq_iff_dvd' (Nat.two_pow_pos e)).mpr d).symm))

private theorem lin (k : ℕ) : thabitNumber (L+T*k) = (3*2^L)*(2^T)^k-1 := by
  change 3*2^(L+T*k)-1=_; rw [pow_add,pow_mul,Nat.mul_assoc]

private theorem quad (k : ℕ) : third (385480+T*k) = (9*2^770959)*(2^(2*T))^k-1 := by
  change 9*2^(2*(385480+T*k)-1)-1=_
  rw [show 2*(385480+T*k)-1=770959+(2*T)*k by rw [Nat.mul_assoc 2 T k]; omega,pow_add,pow_mul,Nat.mul_assoc]

private theorem from_progression {p a e t : ℕ} [Fact p.Prime] (odd : Odd p) (apos : 0<a) (tpos : t≠0)
    (seed : a*2^e ≡ 1 [MOD p]) (one : 2^t ≡ 1 [MOD p]) (simple : ¬p^2 ∣ 2^t-1)
    (f : ℕ → ℕ) (eq : ∀ k, f k = (a*2^e)*(2^t)^k-1) (j : ℕ) :
    ∃! r : Fin (p^j), ∀ k : ℕ, p^(j+1) ∣ f k ↔ k ≡ r.val [MOD p^j] := by
  have h := ThabitPrimePowerClasses.unique_lift (p:=p) (A:=a*2^e) (g:=2^t) odd
    (Nat.mul_pos apos (Nat.two_pow_pos e)) (one_lt_pow' (by decide : 1<(2:ℕ)) tpos) seed one simple j
  simpa only [eq] using h

private theorem linear_step : 2^T ≡ 1 [MOD P] ∧ ¬P^2 ∣ 2^T-1 :=
  simple (e:=T) (bits:=34) (r:=91887287343717745221) (by decide) (by decide +kernel) (by decide) (by decide)
private theorem third_step : 2^(2*T) ≡ 1 [MOD P] ∧ ¬P^2 ∣ 2^(2*T)-1 :=
  simple (e:=2*T) (bits:=35) (r:=183774574687435490441) (by decide) (by decide +kernel) (by decide) (by decide)
private theorem linear_seed : 3*2^L ≡ 1 [MOD P] :=
  residue (a:=3) (e:=L) (bits:=33) (v:=1) (m:=P) (by decide) (by decide +kernel)
private theorem third_seed : 9*2^770959 ≡ 1 [MOD P] :=
  residue (a:=9) (e:=770959) (bits:=20) (v:=1) (m:=P) (by decide) (by decide +kernel)

theorem linear_all (j : ℕ) : ∃! r : Fin (P^j), ∀ k : ℕ,
    P^(j+1) ∣ thabitNumber (L+T*k) ↔ k ≡ r.val [MOD P^j] :=
  from_progression (p:=P) (a:=3) (e:=L) (t:=T) (by decide) (by decide) (by decide)
    linear_seed linear_step.1 linear_step.2 (fun k => thabitNumber (L+T*k)) lin j

theorem third_all (j : ℕ) : ∃! r : Fin (P^j), ∀ k : ℕ,
    P^(j+1) ∣ third (385480+T*k) ↔ k ≡ r.val [MOD P^j] :=
  from_progression (p:=P) (a:=9) (e:=770959) (t:=2*T) (by decide) (by decide) (by decide)
    third_seed third_step.1 third_step.2 (fun k => third (385480+T*k)) quad j

private theorem hit {a e bits : ℕ} (ha : 0<a) (size : e<2^bits)
    (test : a*ThabitArchivedSieve.pow2Mod (P^2) bits e ≡ 1 [MOD P^2]) : P^2 ∣ a*2^e-1 :=
  (Nat.modEq_iff_dvd' (Nat.mul_pos ha (Nat.two_pow_pos e))).mp (residue size test).symm

private theorem locate {p : ℕ} (f : ℕ → ℕ) (r k : ℕ)
    (all : ∃! c : Fin (p^1), ∀ t : ℕ, p^(1+1) ∣ f t ↔ t ≡ c.val [MOD p^1])
    (hr : p^2 ∣ f r) : p^2 ∣ f k ↔ k ≡ r [MOD p] := by
  obtain ⟨c,h,_⟩ := all
  simp only [pow_one] at h
  have root := (h r).mp hr
  exact (h k).trans ⟨fun e => e.trans root.symm,fun e => e.trans root⟩

private theorem lin_cert {n bits : ℕ} (size : n<2^bits)
    (test : 3*ThabitArchivedSieve.pow2Mod (P^2) bits n ≡ 1 [MOD P^2]) : P^2 ∣ thabitNumber n :=
  hit (e:=n) (by decide : 0<3) size test
private theorem quad_cert {n bits : ℕ} (size : 2*n-1<2^bits)
    (test : 9*ThabitArchivedSieve.pow2Mod (P^2) bits (2*n-1) ≡ 1 [MOD P^2]) : P^2 ∣ third n :=
  hit (e:=2*n-1) (by decide : 0<9) size test

private theorem linear_hit : P^2 ∣ thabitNumber (L+T*7909377516) :=
  lin_cert (n:=L+T*7909377516) (bits:=68) (by decide) (by decide +kernel)
private theorem third_hit : P^2 ∣ third (385480+T*18594626736) :=
  quad_cert (n:=385480+T*18594626736) (bits:=69) (by decide) (by decide +kernel)

theorem squares (k : ℕ) : (P^2 ∣ thabitNumber (L+T*k) ↔ k ≡ 7909377516 [MOD P]) ∧
    (P^2 ∣ third (385480+T*k) ↔ k ≡ 18594626736 [MOD P]) :=
  ⟨locate (p:=P) (fun t => thabitNumber (L+T*t)) 7909377516 k (linear_all 1) linear_hit,
   locate (p:=P) (fun t => third (385480+T*t)) 18594626736 k (third_all 1) third_hit⟩

#print axioms linear_all
#print axioms third_all
#print axioms squares
end ThabitLift385480
