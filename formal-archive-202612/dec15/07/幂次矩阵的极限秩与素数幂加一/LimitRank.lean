import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas
open Matrix Polynomial

namespace LimitRank
open Finset

theorem rowDivisor (n d e : ℕ) (h : e ≤ d) :
    n.choose e ∣ n.choose d * d.choose e :=
  ⟨(n-e).choose (d-e), Nat.choose_mul h⟩

theorem projectedDet {ι R S K : Type*} [DecidableEq ι] [Fintype ι]
    [CommRing R] [CommRing S] [CommRing K] [Algebra K S]
    (ρ : R →+* S) (J : Matrix ι ι R) (z : ι → K) (U : S)
    (P : S →ₗ[K] K) (A : K)
    (h : ∀ i j, ρ (J i j) = if i = j then algebraMap K S (z i) * U else 0)
    (hp : P (U ^ Fintype.card ι) = A) :
    P (ρ J.det) = (∏ i, z i) * A := by
  have he : ρ.mapMatrix J = Matrix.diagonal (fun i => algebraMap K S (z i) * U) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h, Matrix.diagonal_apply]
  rw [ρ.map_det, he,Matrix.det_diagonal, Finset.prod_mul_distrib,
    ← map_prod, Finset.prod_const,card_univ,← Algebra.smul_def,P.map_smul,hp,smul_eq_mul]

theorem modulus {ι R S K : Type*} [DecidableEq ι] [Fintype ι]
    [CommRing R] [CommRing S] [CommRing K] [Algebra K S]
    (ρ : R →+* S) (J : Matrix ι ι R) (z : ι → K) (U : S)
    (P : S →ₗ[K] K) (A : K)
    (h : ∀ i j, ρ (J i j) = if i = j then algebraMap K S (z i) * U else 0)
    (hp : P (U ^ Fintype.card ι) = A)
    (hu : ∀ i, IsUnit (z i)) (hv : P (ρ J.det) = 0) : A = 0 := by
  have hz : ∀ T : Finset ι, IsUnit (∏ i ∈ T, z i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi]; exact (hu i).mul ih
  rw [projectedDet ρ J z U P A h hp] at hv
  apply (hz univ).mul_left_cancel
  rwa [mul_zero]

theorem projectRelation {ι κ V K : Type*} [Fintype ι] [Fintype κ]
    [Field K] [AddCommGroup V] [Module K V] (b : ι → V)
    (hb : LinearIndependent K b) (a : ι → κ → K) (z : κ → K)
    (hc : ∑ j, ∑ i, (z j * a i j) • b i = 0)
    (w : ι → K) : ∑ j, z j * (∑ i, a i j * w i) = 0 := by
  rw [Finset.sum_comm] at hc
  simp only [← Finset.sum_smul] at hc
  have h := Fintype.linearIndependent_iff.mp hb _ hc
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_mul,h,zero_mul]

theorem homogeneity {ι R : Type*} [Fintype ι] [CommRing R] (x : ι → R)
    (m : ℕ) (h : ∑ i, x i = 1) :
    (∑ i, x i)^m = 1 := by rw [h,one_pow]

theorem collapse {R : Type*} [Field R] (n f : ℕ) (hn : f ≤ n)
    (c z : R) (hz : z ≠ 0) (h : z^n + c*z^f = 0) :
    c ≠ 0 ∧ z^(n-f) = -c := by
  have hz' : z^f ≠ 0 := pow_ne_zero _ hz
  have he : z^(n-f) + c = 0 := by
    apply mul_right_cancel₀ hz'
    rw [add_mul,← pow_add,Nat.sub_add_cancel hn,h,zero_mul]
  have he' := eq_neg_of_add_eq_zero_left he
  refine ⟨fun hh => ?_, he'⟩
  rw [hh,neg_zero] at he'
  exact pow_ne_zero _ hz he'

theorem relationBlocks {ι κ K V : Type*} [Fintype ι] [Fintype κ] [Field K]
    [AddCommGroup V] [Module K V] (b : ι → V) (h : LinearIndependent K b)
    (c : κ → ι → K) (hc : ∃ j i, c j i ≠ 0) :
    ∃ j, (∑ i, c j i • b i) ≠ 0 := by
  obtain ⟨j,i,hji⟩ := hc
  exact ⟨j,fun hh => hji (Fintype.linearIndependent_iff.mp h (c j) hh i)⟩

theorem scaleError {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b l : ι → K) (q : K)
    (hl : ∑ i, l i = 1) (hp : ∀ i, 0 ≤ l i)
    (ha : ∑ i, b i*l i = 0)
    (hb : ∀ i, |a i-q*b i| ≤ 1) : |∑ i, a i*l i| ≤ 1 := by
  have ht : ∑ i, a i*l i = ∑ i, (a i-q*b i)*l i := by
    simp only [sub_mul, mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,ha,mul_zero,sub_zero]
  rw [ht, abs_le]
  constructor
  · calc
      _ = ∑ i, -(l i) := by rw [Finset.sum_neg_distrib,hl]
      _ ≤ _ := sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_right (abs_le.mp (hb i)).1 (hp i)
  · calc
      _ ≤ ∑ i, l i := sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_right (abs_le.mp (hb i)).2 (hp i)
      _ = 1 := hl

theorem heightConflict {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (H B C q a D J : K) (hh : 0 < H)
    (hj : 0 < J) (hD : 0 ≤ D) (hc : B+H < D)
    (ha : q*D ≤ (a+1)*J) (hq : J*(C+1) ≤ q*H)
    (hu : a*H ≤ B+D*C) : False := by
  have hx := mul_le_mul_of_nonneg_right ha hh.le
  have hy := mul_le_mul_of_nonneg_left hq hD
  have hz := mul_lt_mul_of_pos_right hc hj
  linarith [mul_le_mul_of_nonneg_right hu hj.le]

theorem degreeCount (r q D J A B C : ℕ) (h : C*B^r < J*A)
    (hq : 0 < q) (hd : 0 < D) :
    C*(B*q*D)^r < J*(A*q^r)*D^r := by
  rw [mul_pow, mul_pow]
  have hu := Nat.mul_lt_mul_of_pos_right h (pow_pos hq r)
  have hv := Nat.mul_lt_mul_of_pos_right hu (pow_pos hd r)
  simpa only [mul_assoc] using hv

end LimitRank
#print axioms LimitRank.rowDivisor
#print axioms LimitRank.projectedDet
#print axioms LimitRank.modulus
#print axioms LimitRank.projectRelation
#print axioms LimitRank.homogeneity
#print axioms LimitRank.collapse
#print axioms LimitRank.relationBlocks
#print axioms LimitRank.scaleError
#print axioms LimitRank.heightConflict
#print axioms LimitRank.degreeCount
