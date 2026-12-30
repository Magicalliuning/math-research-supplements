import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MultiMark
open Submodule Module

section Dimension
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem mulSpan {ι : Type} {v : ι → A} {U : Submodule K A} {a x : A}
    (h : ∀ i, a * v i ∈ U) (hx : x ∈ span K (Set.range v)) :
    a * x ∈ U := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ h1 h2 => rw [mul_add]; exact U.add_mem h1 h2
  | smul u x _ ih => rw [mul_smul_comm]; exact U.smul_mem u ih

def box (K : Type) [Field K] [Algebra K A] (z y : A) (b c : ℕ) : Submodule K A :=
  span K (Set.range (fun ij : Fin b × Fin c => z ^ ij.1.val * y ^ ij.2.val))

theorem spanBox {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (z y : A)
    (hz : z^b ∈ span K (Set.range (fun i : Fin b => z ^ i.val)))
    (hy : y^c ∈ box K z y b c)
    (hg : Algebra.adjoin K ({z,y} : Set A) = ⊤) :
    box K z y b c = ⊤ := by
  let U := box K z y b c
  have hmem (i j : ℕ) (hi : i < b) (hj : j < c) : z^i * y^j ∈ U :=
    subset_span ⟨(⟨i,hi⟩, ⟨j,hj⟩),rfl⟩
  have sZ : ∀ x ∈ U, z * x ∈ U := by
    intro x hx
    refine mulSpan (fun ij => ?_) hx
    rw [← mul_assoc, ← pow_succ']
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ij.1.isLt) with he|he
    · exact hmem _ _ he ij.2.isLt
    · rw [Nat.succ_eq_add_one] at he
      rw [he, mul_comm]
      exact mulSpan (fun i => by rw [mul_comm]; exact hmem _ _ i.isLt ij.2.isLt) hz
  have sPow (i : ℕ) : z^i * y^c ∈ U := by
    induction i with
    | zero => simpa using hy
    | succ i ih => rw [pow_succ', mul_assoc]; exact sZ _ ih
  have sY : ∀ x ∈ U, y * x ∈ U := by
    intro x hx
    refine mulSpan (fun ij => ?_) hx
    rw [mul_left_comm, ← pow_succ']
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ij.2.isLt) with he|he
    · exact hmem _ _ ij.1.isLt he
    · rw [Nat.succ_eq_add_one] at he
      rw [he]; exact sPow _
  have sA (a : A) : ∀ x ∈ U, a * x ∈ U := by
    have ha : a ∈ Algebra.adjoin K ({z,y} : Set A) := by rw [hg]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact sZ
      · exact sY
    | algebraMap r => intro x hx; rw [← Algebra.smul_def]; exact U.smul_mem r hx
    | add a b _ _ ia ib => intro x hx; rw [add_mul]; exact U.add_mem (ia x hx) (ib x hx)
    | mul a b _ _ ia ib => intro x hx; rw [mul_assoc]; exact ia _ (ib x hx)
  have hu : (1 : A) ∈ U := by simpa using hmem 0 0 hb hc
  exact eq_top_iff.mpr fun a _ => by simpa using sA a 1 hu

theorem degreeBound {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (z y : A)
    (hz : z^b ∈ span K (Set.range (fun i : Fin b => z ^ i.val)))
    (hy : y^c ∈ box K z y b c)
    (hg : Algebra.adjoin K ({z,y} : Set A) = ⊤) :
    finrank K A ≤ b * c := by
  have h := finrank_range_le_card (R := K)
    (fun ij : Fin b × Fin c => z ^ ij.1.val * y ^ ij.2.val)
  change finrank K (box K z y b c) ≤ _ at h
  rw [spanBox hb hc z y hz hy hg, finrank_top] at h
  simpa using h

-- The lower coefficients after reducing the constant modulo Z^8 + Z^4 + 1.
theorem boundEighty (z y a : A)
    (hz : 1 + z^4 + z^8 = 0)
    (ha : a ∈ span K (Set.range (fun i : Fin 8 => z ^ i.val)))
    (hy : y^10 + z^8 * y^2 + a = 0)
    (hg : Algebra.adjoin K ({z,y} : Set A) = ⊤) :
    finrank K A ≤ 80 := by
  let V := span K (Set.range (fun i : Fin 8 => z ^ i.val))
  have v (i : ℕ) (hi : i < 8) : z^i ∈ V := subset_span ⟨⟨i,hi⟩,rfl⟩
  have h1 : (1 : A) ∈ V := by simpa using v 0 (by decide)
  have h8 : z^8 ∈ V := by
    have he : z^8 = -(1 + z^4) := by linear_combination hz
    rw [he]
    exact V.neg_mem (V.add_mem h1 (v 4 (by decide)))
  have toBox (i : ℕ) (hi : i < 10) (x : A) (hx : x ∈ V) :
      x * y^i ∈ box K z y 8 10 := by
    rw [mul_comm]
    refine mulSpan (fun j => ?_) hx
    rw [mul_comm]
    exact subset_span ⟨(j, ⟨i,hi⟩),rfl⟩
  have ha' : a ∈ box K z y 8 10 := by simpa using toBox 0 (by decide) _ ha
  have h10 : y^10 ∈ box K z y 8 10 := by
    have he : y^10 = -(z^8*y^2 + a) := by linear_combination hy
    rw [he]
    exact (box K z y 8 10).neg_mem ((box K z y 8 10).add_mem
      (toBox 2 (by decide) _ h8) ha')
  exact degreeBound (by decide : 0 < 8) (by decide : 0 < 10) z y h8 h10 hg

theorem reduceZ (z : A) (hz : 1+z^4+z^8 = 0) (x : A)
    (hx : x ∈ Algebra.adjoin K ({z} : Set A)) :
    x ∈ span K (Set.range (fun i : Fin 8 => z ^ i.val)) := by
  let V := span K (Set.range (fun i : Fin 8 => z ^ i.val))
  have v (i : ℕ) (hi : i < 8) : z^i ∈ V := subset_span ⟨⟨i,hi⟩,rfl⟩
  have h1 : (1 : A) ∈ V := by simpa using v 0 (by decide)
  have h8 : z^8 ∈ V := by
    have he : z^8 = -(1 + z^4) := by linear_combination hz
    rw [he]
    exact V.neg_mem (V.add_mem h1 (v 4 (by decide)))
  have hmul : ∀ a ∈ V, x*a ∈ V := by
    induction hx using Algebra.adjoin_induction with
    | mem w hw =>
      obtain rfl : w = z := Set.mem_singleton_iff.mp hw
      intro a ha
      refine mulSpan (fun i => ?_) ha
      rw [← pow_succ']
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi|hi
      · exact v _ hi
      · rw [Nat.succ_eq_add_one] at hi
        rw [hi]; exact h8
    | algebraMap r => intro a ha; rw [← Algebra.smul_def]; exact V.smul_mem r ha
    | add x y _ _ ix iy => intro a ha; rw [add_mul]; exact V.add_mem (ix _ ha) (iy _ ha)
    | mul x y _ _ ix iy => intro a ha; rw [mul_assoc]; exact ix _ (iy _ ha)
  simpa using hmul 1 h1

end Dimension

section Relations
variable {R : Type} [CommRing R]

theorem saturation (F G f U g t H : R)
    (hF : F = f + 2*t) (hG : G = U*f^2 + 2*g)
    (hH : H = g - U*(2*f*t + 2*t^2)) : 2*H = G - U*F^2 := by
  rw [hH,hF,hG]
  ring

theorem unitDirection (z : R) (hz : 1+z^4+z^8 = 0) : z^12 = 1 := by
  linear_combination (z^4-1)*hz

theorem cancelDirection (z y b : R) (m : ℕ) (hz : 1+z^4+z^8 = 0)
    (h : z^m * (y^10 + z^8 * y^2) + b = 0) :
    y^10 + z^8*y^2 + (z^11)^m*b = 0 := by
  have h1 : z^11 * z = 1 := by rw [← pow_succ, unitDirection z hz]
  have h2 : (z^11)^m * z^m = 1 := by rw [← mul_pow, h1, one_pow]
  have ht := congrArg (fun x => (z^11)^m*x) h
  simp only [mul_add, ← mul_assoc, h2, one_mul, mul_zero] at ht
  exact ht

end Relations

theorem specialFiber {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (z y b : A) (m : ℕ) (hz : 1+z^4+z^8 = 0)
    (hb : b ∈ Algebra.adjoin K ({z} : Set A))
    (h : z^m * (y^10 + z^8 * y^2) + b = 0)
    (hg : Algebra.adjoin K ({z,y} : Set A) = ⊤) :
    finrank K A ≤ 80 := by
  have h1 : z ∈ Algebra.adjoin K ({z} : Set A) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have h2 := mul_mem (pow_mem (pow_mem h1 11) m) hb
  exact boundEighty z y _ hz (reduceZ z hz _ h2) (cancelDirection z y b m hz h) hg

theorem fieldRestriction {a d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hd8 : d ≤ 80) (h : 7^a ∣ d * e) : 7^(a-2) ∣ e := by
  have hp : Nat.Prime 7 := by decide
  let : Fact (Nat.Prime 7) := ⟨hp⟩
  have has := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one
    (Nat.mul_ne_zero hd.ne' he.ne')).mp h
  rw [padicValNat.mul hd.ne' he.ne'] at has
  have hsmall : padicValNat 7 d < 3 := by
    by_contra! hf
    have h3 : 7^3 ∣ d := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hd.ne').mpr hf
    have hle := Nat.le_of_dvd hd h3
    omega
  apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one he.ne').mpr
  omega

theorem jointObstruction {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (z y b : A) (m : ℕ) (hz : 1+z^4+z^8 = 0)
    (hb : b ∈ Algebra.adjoin K ({z} : Set A))
    (h : z^m * (y^10 + z^8 * y^2) + b = 0)
    (hg : Algebra.adjoin K ({z,y} : Set A) = ⊤)
    {a e : ℕ} (he : 0 < e) (hd : 0 < finrank K A)
    (hseven : 7^a ∣ finrank K A * e) :
    7^(a-2) ∣ e :=
  fieldRestriction hd he (specialFiber z y b m hz hb h hg) hseven

-- Without dividing out the common 2, no Y-relation is forced by this identity.
theorem lossWithoutDivision {R : Type} [CommRing R] [CharP R 2]
    (g f u y z : R) :
    u*f^2 + 2*(g + z*(y^10+z^8*y^2)) = u*f^2 := by
  have ht : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  rw [ht,zero_mul,add_zero]

end MultiMark

#print axioms MultiMark.mulSpan
#print axioms MultiMark.spanBox
#print axioms MultiMark.degreeBound
#print axioms MultiMark.boundEighty
#print axioms MultiMark.reduceZ
#print axioms MultiMark.saturation
#print axioms MultiMark.unitDirection
#print axioms MultiMark.cancelDirection
#print axioms MultiMark.specialFiber
#print axioms MultiMark.fieldRestriction
#print axioms MultiMark.jointObstruction
#print axioms MultiMark.lossWithoutDivision
