import Horizon
import Capacity
import Ascent

/-!
A one-sided, single-window test at each scale for OEIS A402155.
The functions in the last condition are rational, evaluated by finite
sums of terminal arrows from one prescribed time interval per scale.
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6). Apache-2.0.
Uses the earlier Cesàro estimate developed with Antigravity (Gemini).
-/
noncomputable section
namespace RotorAscent
open Finset RotorMode OMA.S_oeis_a402155

def scoreR (n : ℕ) := Real.pi*((c n 0:ℝ) - n*q 0)

def probeR (k n : ℕ) : ℚ :=
  ∑ p ∈ horizon 0 (2*k), rationalCell p.1 (p.2-1) (arrow n p)

lemma compareR (k n : ℕ) : (probeR k n:ℝ) = Real.pi * localMode n (2*k) 0 := by
  rw [probeR,localMode,mul_sum,Rat.cast_sum]
  apply sum_congr rfl
  intro p _
  rw [angle_arrow]
  simpa only [term,sub_zero] using cast_term n 0 p

theorem finite_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k → ∀ u v : ℕ, u ≤ v → v ≤ u+4*k^2 →
      |scoreR v-scoreR u + ((probeR k v:ℝ)-probeR k u)| ≤ C := by
  refine ⟨Real.pi*50225045,by positivity,fun k hk u v le size => ?_⟩
  have t : v-u ≤ (2*k)^2 := by rw [mul_pow];norm_num;omega
  have z := finite_window u (v-u) (2*k) 0 (by omega) t
  rw [Nat.add_sub_of_le le,Nat.cast_sub le] at z
  have a := mul_le_mul_of_nonneg_left z Real.pi_pos.le
  rw [compareR,compareR,scoreR,scoreR]
  have eq : Real.pi*((c v 0:ℝ)-v*q 0) - Real.pi*((c u 0:ℝ)-u*q 0) +
      (Real.pi*localMode v (2*k) 0 - Real.pi*localMode u (2*k) 0) =
      Real.pi*((c v 0:ℝ)-c u 0-((v:ℝ)-u)*q 0+localMode v (2*k) 0-localMode u (2*k) 0) := by ring
  rw [eq,abs_mul,abs_of_pos Real.pi_pos]
  exact a

theorem bounded_average :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n : ℕ, |scoreR (n+1)-scoreR n| ≤ B) ∧
      ∀ m : ℕ, |∑ j ∈ range m, scoreR j| ≤ B*m := by
  obtain ⟨A,p,h⟩ := RotorLog.cesaro_discrepancy_bounded
  let B := Real.pi * (A+1+|q 0|)
  have z : 0 ≤ B := by unfold B;positivity
  refine ⟨B,z,fun n => ?_,fun m => ?_⟩
  · have e : |(c (n+1) 0:ℝ)-c n 0| ≤ 1 := by
      have t := RotorDual.landing_step n 0
      have s : |(c (n+1) 0:ℤ)-c n 0| ≤ 1 := by rw [t];split <;> norm_num
      exact_mod_cast s
    have w : scoreR (n+1)-scoreR n=Real.pi*((c (n+1) 0:ℝ)-c n 0-q 0) := by
      unfold scoreR
      rw [Nat.cast_succ];ring
    rw [w,abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [e,p])) Real.pi_pos.le
  · by_cases t : m=0
    · simp [t]
    have u := h m (by omega)
    have d : 0 < (m:ℝ) := by positivity
    rw [abs_div,abs_of_pos d,div_le_iff₀ d] at u
    unfold scoreR B
    rw [← mul_sum,abs_mul,abs_of_pos Real.pi_pos,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact u.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (q 0)]) d.le)

def noStair : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ ∀ k : ℕ, 2 ≤ k → ∀ t : ℕ → ℕ,
    (∀ i ≤ L, 4*L*k^2 ≤ t i ∧ t i ≤ 4*(L+1)*k^2) →
    (∀ i < L, t i < t (i+1)) → ∃ i < L, probeR k (t (i+1)) < probeR k (t i)+1

theorem one_sided :
    (∀ m : ℤ, ∃ B : ℝ, ∀ n : ℕ, |(c n m:ℝ) - n*q m| ≤ B) ↔ noStair := by
  obtain ⟨B,p,h,u⟩ := bounded_average
  obtain ⟨C,q',v⟩ := finite_error
  have core : (∃ D : ℝ, ∀ n, |scoreR n| ≤ D) ↔ noStair :=
    slab_criterion scoreR probeR p q' h u v
  rw [← core,origin_equivalence,← test_iff]
  constructor
  · rintro ⟨D,hD⟩
    refine ⟨Real.pi*D,fun n => ?_⟩
    rw [scoreR,abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (hD n) Real.pi_pos.le
  · rintro ⟨D,hD⟩
    refine ⟨D/Real.pi,fun n => ?_⟩
    have t := hD n
    rw [scoreR,abs_mul,abs_of_pos Real.pi_pos,mul_comm] at t
    exact (le_div_iff₀ Real.pi_pos).mpr t

end RotorAscent
end
#print axioms RotorAscent.finite_error
#print axioms RotorAscent.bounded_average
#print axioms RotorAscent.one_sided
