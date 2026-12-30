import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Linarith
open MvPolynomial Finset

namespace PurePower
theorem radix {Q a b c d : ℕ} (hb : b < Q) (hd : d < Q)
    (he : Q*a+b = Q*c+d) : a = c ∧ b = d := by
  have ht := congrArg (fun x => x % Q) he
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd] at ht
  have hq : 0 < Q := Nat.zero_lt_of_lt hb
  have hv := congrArg (fun x => x / Q) he
  simp only [Nat.mul_add_div hq,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hd,Nat.add_zero] at hv
  exact ⟨hv,ht⟩

theorem residueIndependent {ι κ K F : Type*} [Fintype ι] [Fintype κ]
    [Field K] [Field F] [Algebra K F] (Q : ℕ)
    (x y : ι → F) (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (hx : AlgebraicIndependent K x)
    (hy : ∀ i, y i = algebraMap K F (c i) * (x i)^Q)
    (a b : κ → ι → ℕ) (hb : ∀ j i, b j i < Q)
    (hab : ∀ j k, a j = a k → b j = b k → j = k) :
    LinearIndependent K (fun j => ∏ i, x i ^ b j i * y i ^ a j i) := by
  classical
  let d : κ → (ι →₀ ℕ) := fun j =>
    Finsupp.equivFunOnFinite.symm (fun i => Q * a j i + b j i)
  have hinj : Function.Injective d := by
    intro j k hjk
    have ht (i : ι) : a j i = a k i ∧ b j i = b k i := by
      apply radix (hb j i) (hb k i)
      simpa [d] using Finsupp.ext_iff.mp hjk i
    exact hab j k (funext fun i => (ht i).1) (funext fun i => (ht i).2)
  let C : κ → K := fun j => ∏ i, c i ^ a j i
  have hC (j : κ) : C j ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (hc i))
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let P : MvPolynomial ι K := ∑ k, monomial (d k) (g k * C k)
  have hp : aeval x P = (0 : F) := by
    unfold P
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [aeval_monomial, Finsupp.prod_pow, map_mul, mul_assoc, Algebra.smul_def]
    congr 1
    unfold C
    rw [map_prod, ← prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [d,Finsupp.equivFunOnFinite_symm_apply_apply,map_pow,hy,
      mul_pow,pow_add,pow_mul]
    ring
  have hz : P = 0 := hx (by rw [hp,map_zero])
  have hh := congrArg (MvPolynomial.coeff (d j)) hz
  simpa [P, coeff_sum, coeff_monomial, hinj.eq_iff,hC] using hh

theorem heightRemainder {F : Type*} [Field F] (t : F) (ht : t ≠ 0)
    (g Q M : ℕ) :
    (t^g)^Q / (t^M)^(Q*g/M) = t^(Q*g%M) := by
  rw [← pow_mul, ← pow_mul, div_eq_iff (pow_ne_zero _ ht), ← pow_add,
    Nat.mod_add_div,mul_comm g Q]

theorem reduction {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u c p f : R) (h : u = c + p*f) (h0 : φ p = 0) :
    φ u = φ c := by simp [h,h0]

theorem fibreDim (r a b : ℕ) (h : 1 ≤ a) (hd : 1+b = a+r) :
    r ≤ b := by omega

theorem relationSurvives {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (v c : ι → R) (i : ι)
    (hc : c i = 1) (h : ∑ j, c j*v j = 0) :
    (∑ j, φ (c j) * φ (v j) = 0) ∧ φ (c i) ≠ 0 := by
  constructor
  · simpa only [map_sum,map_mul,map_zero] using congrArg φ h
  simp [hc]

theorem denominator {ι R : Type*} [Fintype ι] [Field R]
    (v c : ι → R) (i : ι) (hc : c i ≠ 0) (h : ∑ j, c j*v j = 0) :
    (∑ j, (c j / c i) * v j = 0) ∧ c i / c i = 1 := by
  refine ⟨?_, div_self hc⟩
  simp_rw [div_mul_eq_mul_div]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,h,zero_mul]

theorem unitNonzero {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (u c p f : R) (hu : IsUnit u) (h : u = c + p*f)
    (h0 : φ p = 0) : φ c ≠ 0 := by
  rw [← reduction φ u c p f h h0]
  exact (hu.map φ).ne_zero

theorem degreeCost (r k Q D A : ℕ) (h : A ≤ Q*D) (hd : 1 ≤ D) :
    r*Q + (k+1)*Q*D + A ≤ (r+k+2)*Q*D := by
  have hh := Nat.mul_le_mul_left (r*Q) hd
  linarith

end PurePower
#print axioms PurePower.radix
#print axioms PurePower.residueIndependent
#print axioms PurePower.heightRemainder
#print axioms PurePower.reduction
#print axioms PurePower.fibreDim
#print axioms PurePower.relationSurvives
#print axioms PurePower.denominator
#print axioms PurePower.unitNonzero
#print axioms PurePower.degreeCost
