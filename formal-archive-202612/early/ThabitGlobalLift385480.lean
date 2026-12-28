import ThabitLift385480
import ThabitProductPrimeFactors

/-! Three complete divisibility classes for each positive power of 21370498439
in the product of the three entries of the Thābit problem. -/
namespace ThabitGlobalLift385480
open ThabitLogarithmicEscape (product)
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)
private abbrev P := 21370498439
private abbrev T := 10685249219
private abbrev L := 5343010089

private theorem lift_from_class {p s t j n r : ℕ} (st : s<t) (f : ℕ → ℕ)
    (base : p ∣ f n ↔ n ≡ s [MOD t])
    (lift : ∀ k, p^(j+1) ∣ f (s+t*k) ↔ k ≡ r [MOD p^j]) :
    p^(j+1) ∣ f n ↔ n ≡ s+t*r [MOD t*p^j] := by
  have project : n ≡ s+t*r [MOD t*p^j] → n ≡ s [MOD t] := fun h =>
    (h.of_dvd (dvd_mul_right ..)).trans (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl s)).symm
  have represent (h : n ≡ s [MOD t]) : s+t*(n/t)=n := by
    change n%t=s%t at h; rw [Nat.mod_eq_of_lt st] at h
    simpa only [h] using Nat.mod_add_div n t
  have atIndex (k : ℕ) : k ≡ r [MOD p^j] ↔ s+t*k ≡ s+t*r [MOD t*p^j] := by
    rw [Nat.ModEq.add_iff_left (Nat.ModEq.refl s),Nat.ModEq.mul_left_cancel_iff' (by omega : t≠0)]
  constructor
  · intro h
    have rep := represent (base.mp ((dvd_pow_self p (Nat.succ_ne_zero j)).trans h))
    have v := (atIndex (n/t)).mp ((lift _).mp (by simpa only [rep] using h))
    rwa [rep] at v
  · intro h
    have rep := represent (project h)
    have v := (lift (n/t)).mpr ((atIndex _).mpr (by simpa only [rep] using h))
    rwa [rep] at v

private theorem split {p a b j : ℕ} (pr : p.Prime) (cop : a.Coprime b) :
    p^j ∣ a*b ↔ p^j ∣ a ∨ p^j ∣ b := by
  constructor
  · intro h
    by_cases dv : p ∣ a
    · left
      have rb : p.Coprime b := pr.coprime_iff_not_dvd.mpr (fun q => pr.not_dvd_one (by simpa only [cop.gcd_eq_one] using Nat.dvd_gcd dv q))
      exact (rb.pow_left j).dvd_of_dvd_mul_right h
    · right
      exact ((pr.coprime_iff_not_dvd.mpr dv).pow_left j).dvd_of_dvd_mul_left h
  · exact fun h => h.elim (fun d => dvd_mul_of_dvd_left d _) (fun d => dvd_mul_of_dvd_right d _)

theorem three_classes (j : ℕ) : ∃ x y : Fin (P^j), ∀ n > 7,
    P^(j+1) ∣ product n ↔ n ≡ L+T*x.val+1 [MOD T*P^j] ∨
      n ≡ L+T*x.val [MOD T*P^j] ∨ n ≡ 385480+T*y.val [MOD T*P^j] := by
  obtain ⟨x,hx,_⟩ := ThabitLift385480.linear_all j
  obtain ⟨y,hy,_⟩ := ThabitLift385480.third_all j
  refine ⟨x,y,fun n hn => ?_⟩
  have lin (e : ℕ) := lift_from_class (p:=P) (s:=L) (t:=T) (j:=j) (n:=e) (r:=x.val) (by decide) thabitNumber ThabitFactor385480.linear hx
  have quad := lift_from_class (p:=P) (s:=385480) (t:=T) (j:=j) (n:=n) (r:=y.val) (by decide) third (ThabitFactor385480.quadratic (by omega)) hy
  have pr : Nat.Prime P := (inferInstance : Fact (Nat.Prime P)).out
  obtain ⟨pq,prr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  change (thabitNumber (n-1)).Coprime (thabitNumber n) at pq
  change (thabitNumber (n-1)).Coprime (third n) at prr
  change (thabitNumber n).Coprime (third n) at qr
  change (P^(j+1) ∣ (thabitNumber (n-1)*thabitNumber n)*third n) ↔ _
  rw [split pr (prr.mul_left qr),split pr pq,lin (n-1),lin n,quad,or_assoc]
  have shift : n-1+1=n := by omega
  rw [←Nat.ModEq.add_iff_right (a:=n-1) (b:=L+T*x.val) (Nat.ModEq.refl 1),shift]

#print axioms three_classes
end ThabitGlobalLift385480
