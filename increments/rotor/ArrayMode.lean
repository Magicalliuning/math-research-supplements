import ArrayBridge
import Transfer
import NeighborMass

/-!
Reduction of the accepted-digit score to the rational inverse-square
mode at the origin. No history is assumed of an input array.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155
open RotorCycles (ZTable Digits Decode readout exitValue)

def fieldMode (d : ZTable) : ℚ :=
  ∑ᶠ p : Pt, rationalCell p.1 (p.2-1) (d p).toNat

def region (H : ℕ) := Icc (-(H:ℤ)) (H:ℤ) ×ˢ Icc (1:ℤ) H

variable {n H : ℕ} {d : ZTable}

lemma static_sum (h : Digits H d) (m : ℤ) :
    staticMode (fun p => (d p).toNat) m =
      ∑ p ∈ region H, angular m (d p).toNat p := by
  apply finsum_eq_sum_of_support_subset
  intro p hp
  have ne : d p ≠ 0 := by
    intro z
    apply hp
    simp only [z,Int.toNat_zero]
    exact (empty_phase _ _).1
  have a := h.2 p ne
  change p ∈ region H
  simp only [region,mem_product,mem_Icc]
  omega

lemma static_cast (h : Digits H d) :
    (fieldMode d:ℝ) = Real.pi*staticMode (fun p => (d p).toNat) 0 := by
  have a : fieldMode d = ∑ p ∈ region H, rationalCell p.1 (p.2-1) (d p).toNat := by
    apply finsum_eq_sum_of_support_subset
    intro p hp
    have ne : d p ≠ 0 := by
      intro z
      apply hp
      norm_num [rationalCell,z]
    have t := h.2 p ne
    change p ∈ region H
    simp only [region,mem_product,mem_Icc]
    omega
  rw [a,static_sum h,mul_sum,Rat.cast_sum]
  apply sum_congr rfl
  intro p _
  have z : (d p).toNat < 4 := by have := h.1 p;omega
  have cancel (a b : ℝ) : Real.pi * (a / (Real.pi*b)) = a/b := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    calc
      _ = Real.pi * Real.pi⁻¹ * (a*b⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ Real.pi_ne_zero,one_mul]
  simp only [angular,tag,vert,horiz,rationalCell,sub_zero,Nat.mod_eq_of_lt z]
  interval_cases t : (d p).toNat <;> norm_num [mul_add,cancel,add_div]

theorem pair_bridge (h : Decode n H d) :
    |(((2*(exitValue H d 0+exitValue H d 1)-(n:ℤ):ℤ):ℝ) +
      4*(fieldMode d:ℝ)/Real.pi)| ≤ 50012270 := by
  let f (p : Pt) := (d p).toNat
  have t : |staticMode f 0 - staticMode f 1| ≤ 5293 := by
    dsimp only [f]
    rw [static_sum h.1,static_sum h.1,← sum_sub_distrib]
    have s := adjacent_sum 1 f (region H) (fun _ hp => (mem_Icc.mp (mem_product.mp hp).2).1)
    norm_num only [sub_self] at s
    exact (abs_sum_le_sum_abs _ _).trans s
  have u := digit_error h 0
  have v := digit_error h 1
  have qeq : (n:ℝ)*(q 0+q 1) = (n:ℝ)/2 := by rw [RotorTwoSites.pair_probability]; ring
  have r : 4*(fieldMode d:ℝ)/Real.pi = 4*staticMode f 0 := by
    rw [static_cast h.1]
    unfold f
    field_simp [Real.pi_ne_zero]
  rw [r,readout h,readout h]
  push_cast
  unfold f at t ⊢
  rw [abs_le] at t u v ⊢
  constructor <;> linarith only [t,u,v,qeq]

def scoreBound : Prop :=
  ∃ B : ℤ, ∀ (n H : ℕ) (d : ZTable), Decode n H d →
    |2*(exitValue H d 0+exitValue H d 1)-(n:ℤ)| ≤ B

def modeBound : Prop :=
  ∃ B : ℕ, ∀ (n H : ℕ) (d : ZTable), Decode n H d → |fieldMode d| ≤ B

theorem array_equivalence : scoreBound ↔ modeBound := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨M,hM⟩ := exists_nat_gt ((((B:ℝ)+50012270)*Real.pi)/4)
    refine ⟨M,fun n H d hd => ?_⟩
    have q : |((2*(exitValue H d 0+exitValue H d 1)-(n:ℤ):ℤ):ℝ)| ≤ (B:ℝ) := by
      exact_mod_cast h n H d hd
    have a := pair_bridge hd
    have b : 4*(fieldMode d:ℝ)/Real.pi ≤ (B:ℝ)+50012270 ∧
        -((B:ℝ)+50012270) ≤ 4*(fieldMode d:ℝ)/Real.pi := by
      rw [abs_le] at q a
      constructor <;> linarith only [q,a]
    have e := (div_le_iff₀ Real.pi_pos).mp b.1
    have t := (le_div_iff₀ Real.pi_pos).mp b.2
    have s : |(fieldMode d:ℝ)| ≤ (M:ℝ) := by
      rw [abs_le]
      constructor <;> linarith only [e,t,hM]
    exact_mod_cast s
  · rintro ⟨M,h⟩
    obtain ⟨B,hB⟩ := exists_nat_gt (50012270+4*(M:ℝ)/Real.pi)
    refine ⟨(B:ℤ),fun n H d hd => ?_⟩
    have q : |(fieldMode d:ℝ)| ≤ (M:ℝ) := by exact_mod_cast h n H d hd
    have u : |4*(fieldMode d:ℝ)/Real.pi| ≤ 4*(M:ℝ)/Real.pi := by
      rw [abs_div,abs_of_pos Real.pi_pos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (by norm_num)) Real.pi_pos.le
    have a := pair_bridge hd
    have b : |((2*(exitValue H d 0+exitValue H d 1)-(n:ℤ):ℤ):ℝ)| ≤ (B:ℝ) := by
      rw [abs_le] at u a ⊢
      constructor <;> linarith only [u,a,hB]
    exact_mod_cast b

end RotorMode
end
#print axioms RotorMode.pair_bridge
#print axioms RotorMode.array_equivalence
