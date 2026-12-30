import ThabitThirdClass388619
import ThabitSmoothSupport
import ThabitProductPrimeFactors

/-! Lift the exact factor progression to its square. In every other lift the
factor occurs just once and its successor divides the sum of divisors. -/
namespace ThabitThirdLift388619
open ThabitPrimeSieve (third)
open ThabitLogarithmicEscape (product)
open ArithmeticFunction
set_option maxRecDepth 12000
private abbrev P := 6938546513
private abbrev T := 1734636628
private abbrev A := 6409371344
private abbrev B := 1392592347
private abbrev R := 3640699802
private abbrev E (k : ℕ) := 388619+T*k

private theorem lift_pow (p b k : ℕ) : (1+p*b)^k ≡ 1+p*b*k [MOD p*p] := by
  induction k with
  | zero => simp only [pow_zero,Nat.mul_zero,Nat.add_zero]; rfl
  | succ k ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    rw [show (1+p*b*k)*(1+p*b)=1+p*b*(k+1)+(p*p)*(b*b*k) by ring]
    exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm

private theorem linearize (k : ℕ) : third (E k) ≡ P*(A+B*k) [MOD P*P] := by
  have seed := ((ThabitThirdFactor.pow2Mod_spec (P*P) 20 777237 (by decide)).symm.mul_left 9).trans (show 9*ThabitArchivedSieve.pow2Mod (P*P) 20 777237≡1+P*A [MOD P*P] by decide +kernel)
  have step := (ThabitThirdFactor.pow2Mod_spec (P*P) 34 (2*T) (by decide)).symm.trans (show ThabitArchivedSieve.pow2Mod (P*P) 34 (2*T)≡1+P*B [MOD P*P] by decide +kernel)
  have both := seed.mul ((step.pow k).trans (lift_pow P B k))
  have prod : (1+P*A)*(1+P*B*k) = (P*(A+B*k)+1)+(P*P)*(A*B*k) := by ring
  rw [prod] at both
  have eq := both.trans (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  apply Nat.ModEq.add_right_cancel' 1
  change 9*2^(2*E k-1)-1+1 ≡ _ [MOD P*P]
  rw [Nat.sub_add_cancel (by have := Nat.two_pow_pos (2*E k-1); omega),show 2*E k-1=777237+(2*T)*k by dsimp [E,T]; omega,pow_add,pow_mul,←Nat.mul_assoc]
  exact eq

theorem square_class (k : ℕ) : P*P∣third (E k) ↔ k≡R [MOD P] := by
  rw [(linearize k).dvd_iff (dvd_refl (P*P)),Nat.mul_dvd_mul_iff_left (by decide : 0<P)]
  have root : A+B*R ≡ 0 [MOD P] := by decide
  have inv : 1683955291*B≡1 [MOD P] := by decide
  constructor
  · intro dvd
    have z := (Nat.modEq_zero_iff_dvd.mpr dvd).trans root.symm
    have c := (z.add_left_cancel' A).mul_left 1683955291
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at c
    simpa only [one_mul] using (inv.mul_right k).symm.trans (c.trans (inv.mul_right R))
  · intro eq
    exact Nat.modEq_zero_iff_dvd.mp (((eq.mul_left B).add_left A).trans root)

private theorem p_prime : Nat.Prime P := by
  apply lucas_primality _ (3 : ZMod 6938546513)
  · change (3 : ZMod 6938546513)^6938546512=1; reduce_mod_char
  · intro q pr dv
    have mem := (Nat.mem_primeFactorsList (by decide : (6938546512:ℕ)≠0)).mpr ⟨pr,dv⟩
    rw [show (6938546512:ℕ).primeFactorsList=[2,2,2,2,2887,150211] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at mem
    rcases mem with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem divides_product (k : ℕ) : P∣product (E k) := by
  apply dvd_mul_of_dvd_right
  apply (ThabitThirdClass388619.exact_class (by dsimp [E]; omega)).mpr
  exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm

private theorem successor {p x : ℕ} (pr : p.Prime) (dv : p∣x) (exactOne : ¬p*p∣x) : p+1∣sigma 1 x := by
  obtain ⟨u,rfl⟩ := dv
  have cop := pr.coprime_iff_not_dvd.mpr (fun h => exactOne (Nat.mul_dvd_mul_left p h))
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,ThabitDyadicProducts.sigma_prime pr]
  exact dvd_mul_right ..

theorem sigma_divisor {k : ℕ} (miss : ¬k≡R [MOD P]) : P+1∣sigma 1 (product (E k)) := by
  have hn : 7<E k := by dsimp [E]; omega
  have dv := (ThabitThirdClass388619.exact_class (by omega : 0<E k)).mpr (show E k≡388619 [MOD T] from (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm)
  have localDiv := successor p_prime dv (fun h => miss ((square_class k).mp h))
  obtain ⟨_,pr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  change P+1∣sigma 1 ((ThabitRoughComposite.tripleAt (E k) 0*ThabitRoughComposite.tripleAt (E k) 1)*ThabitRoughComposite.tripleAt (E k) 2)
  rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr)]
  exact dvd_mul_of_dvd_right localDiv _

theorem nonsmooth (k : ℕ) : ¬ThabitSmoothDivisorSums.Smooth (sigma 1 (product (E k))) := by
  have odd_entry {a e : ℕ} (he : 0<e) (ap : 0<a) : Odd (a*2^e-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [pow_succ,←Nat.mul_assoc]; have := Nat.mul_pos ap (Nat.two_pow_pos j); exact Nat.odd_iff.mpr (by omega)
  have large : 7<E k := by dsimp [E]; omega
  have odd : Odd (product (E k)) := ((odd_entry (by omega : 0<E k-1) (by decide : 0<3)).mul (odd_entry (by omega : 0<E k) (by decide : 0<3))).mul (odd_entry (by omega : 0<2*E k-1) (by decide : 0<9))
  intro sm
  have ok := (ThabitSmoothDivisorSums.factors odd sm).2 P p_prime (divides_product k)
  exact (ThabitSmoothSupport.support (P+1)).mpr ⟨1021,by norm_num,by decide,by decide⟩ ok

#print axioms square_class
#print axioms sigma_divisor
#print axioms nonsmooth
end ThabitThirdLift388619
