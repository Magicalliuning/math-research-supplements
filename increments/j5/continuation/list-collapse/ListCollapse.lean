import ListPencils
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Convex combinations of ordered prefix tests from the same pencil
are dominated by a single real rank-one test. The replacement preserves
the squared length and works for all indices simultaneously. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace Qutrit.CommonList

def rms (a b : ℝ) (p q : Triple) : Triple :=
  fun i => Real.sqrt (a * p i^2 + b * q i^2)

theorem rms_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Triple) (i : Fin 3) :
    rms a b p q i ^ 2 = a * p i^2 + b * q i^2 :=
  Real.sq_sqrt (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)))

theorem rms_cross {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Triple) (i j : Fin 3) :
    a * (p i * p j) + b * (q i * q j) ≤ rms a b p q i * rms a b p q j := by
  have hnn : 0 ≤ rms a b p q i * rms a b p q j :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ hnn
  rw [mul_pow, rms_sq ha hb, rms_sq ha hb]
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p i * q j - p j * q i))
  linear_combination h

theorem rms_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Triple) :
    mass (rms a b p q) = a * mass p + b * mass q := by
  simp only [mass,rms_sq ha hb]
  ring

theorem step_anti (i : Fin 8) : Antitone (step i) := by
  intro j k hjk
  simp only [step]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

theorem charge_rms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {d : Fin 9} (hd : 1 ≤ d) (e : Fin 9) (p q : Triple) (i : Fin 8) :
    a * charge d e p i + b * charge d e q i ≤ charge d e (rms a b p q) i := by
  have h01 := mul_le_mul_of_nonneg_left (rms_cross ha hb p q 0 1)
    (sub_nonneg.mpr (step_anti i (show (0 : Fin 9) ≤ 7 by decide)))
  have h02 := mul_le_mul_of_nonneg_left (rms_cross ha hb p q 0 2)
    (sub_nonneg.mpr (step_anti i hd))
  have h12 := mul_le_mul_of_nonneg_left (rms_cross ha hb p q 1 2)
    (sub_nonneg.mpr (step_anti i (show (2 : Fin 9) ≤ 4 by decide)))
  simp only [charge,halfForm,LinearMap.coe_mk,AddHom.coe_mk,rms_sq ha hb]
  linear_combination h01 + h02 + h12

theorem envelope_convex (S : Mask) : Convex ℝ (Envelope S) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨p,hp,hu⟩ := hx
  obtain ⟨q,hq,hv⟩ := hy
  refine ⟨(rms a b p.1 q.1, rms a b p.2 q.2), ?_, ?_⟩
  · simp only [both,rms_mass ha hb]
    unfold both at hp hq
    linear_combination a * hp + b * hq + hab
  · intro i hi
    have h := add_le_add (mul_le_mul_of_nonneg_left (hu i hi) ha)
      (mul_le_mul_of_nonneg_left (hv i hi) hb)
    change a * x i + b * y i ≤ _
    refine h.trans ?_
    simp only [score,Pi.add_apply]
    have h₁ := charge_rms ha hb (show (1 : Fin 9) ≤ 5 by decide) 6 p.1 q.1 i
    have h₂ := charge_rms ha hb (show (1 : Fin 9) ≤ 6 by decide) 5 p.2 q.2 i
    linear_combination h₁ + h₂

/-- The two possible orders differ only at the sixth partial sum. -/
theorem charge_agree (p : Triple) (i : Fin 8) (hi : i ≠ 5) :
    charge 5 6 p i = charge 6 5 p i := by
  have h : step i 5 = step i 6 := by
    simp only [step]
    split_ifs <;> first | rfl | omega
  simp only [charge,halfForm,LinearMap.coe_mk,AddHom.coe_mk,h]

theorem one_triple {S : Mask} (hS : (5 : Fin 8) ∉ S) {b : Fees} (hb : b ∈ Envelope S) :
    ∃ p : Triple, mass p = 1 ∧ (∀ j, 0 ≤ p j) ∧ ∀ i ∈ S, b i ≤ charge 5 6 p i := by
  obtain ⟨p,hp,h⟩ := hb
  refine ⟨rms 1 1 p.1 p.2, ?_, fun _ => Real.sqrt_nonneg _, ?_⟩
  · rw [rms_mass zero_le_one zero_le_one,one_mul,one_mul]
    exact hp
  · intro i hi
    refine (h i hi).trans ?_
    have hne : i ≠ 5 := fun e => hS (e ▸ hi)
    change charge 5 6 p.1 i + charge 6 5 p.2 i ≤ _
    rw [← charge_agree p.2 i hne]
    simpa only [one_mul] using
      charge_rms zero_le_one zero_le_one (show (1 : Fin 9) ≤ 5 by decide) 6 p.1 p.2 i

theorem positive_pair {S : Mask} {b : Fees} (hb : b ∈ Envelope S) :
    ∃ p : Param, both p = 1 ∧ (∀ j, 0 ≤ p.1 j ∧ 0 ≤ p.2 j) ∧
      ∀ i ∈ S, b i ≤ score p i := by
  obtain ⟨p,hp,h⟩ := hb
  refine ⟨(rms 1 0 p.1 0, rms 1 0 p.2 0), ?_, fun _ => ⟨Real.sqrt_nonneg _,Real.sqrt_nonneg _⟩,?_⟩
  · simpa only [both,rms_mass zero_le_one le_rfl,one_mul,zero_mul,add_zero] using hp
  · intro i hi
    refine (h i hi).trans ?_
    simp only [score,Pi.add_apply]
    apply add_le_add
    · simpa only [one_mul,zero_mul,add_zero] using
        charge_rms zero_le_one le_rfl (show (1 : Fin 9) ≤ 5 by decide) 6 p.1 0 i
    · simpa only [one_mul,zero_mul,add_zero] using
        charge_rms zero_le_one le_rfl (show (1 : Fin 9) ≤ 6 by decide) 5 p.2 0 i

#print axioms charge_rms
#print axioms envelope_convex
#print axioms one_triple
#print axioms positive_pair
end Qutrit.CommonList
