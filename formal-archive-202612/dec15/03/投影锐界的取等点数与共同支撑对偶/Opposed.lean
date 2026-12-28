import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace Opposed

def Q (M u d m r t z : ℝ) : ℝ :=
  (4*m-M-2*d)*r^2 + 2*(u-d)*r*t + u*t^2 + 2*d*t*z + M*z^2

def cost (M u d t z : ℝ) : ℝ :=
  (1-z^2)*M + (2*t-t^2)*u + 2*(1-t+t*z)*d

variable (M u d m : ℝ)

theorem split (r t z : ℝ) :
    M*(M*u-d^2)*Q M u d m r t z =
    (M*u-d^2)*(M*z+d*t)^2 +
    ((M*u-d^2)*t+M*(u-d)*r)^2 +
    M*((M*u-d^2)*(4*m-M-2*d)-M*(u-d)^2)*r^2 := by
  unfold Q
  ring

theorem test (t z : ℝ) :
    Q M u d m 1 (-t) z = 4*m-cost M u d t z := by
  unfold Q cost
  ring

theorem maxPoint (hm : 0 < M) (hd : 0 ≤ d) (hu : d ≤ u) (hb : u ≤ M)
    (hk : 0 < M*u-d^2) :
    M*(u-d)/(M*u-d^2) ∈ Set.Icc (0:ℝ) 1 ∧
    d*(u-d)/(M*u-d^2) ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact ⟨div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hu)) hk.le,
      (div_le_iff₀ hk).mpr (by nlinarith)⟩
  · exact ⟨div_nonneg (mul_nonneg hd (sub_nonneg.mpr hu)) hk.le,
      (div_le_iff₀ hk).mpr (by nlinarith)⟩

theorem attained (hk : 0 < M*u-d^2) :
    cost M u d (M*(u-d)/(M*u-d^2)) (d*(u-d)/(M*u-d^2)) =
    M+2*d+M*(u-d)^2/(M*u-d^2) := by
  unfold cost
  let v := (u-d)/(M*u-d^2)
  have hv : v*(M*u-d^2)=u-d := (eq_div_iff hk.ne').mp rfl
  rw [mul_div_assoc M (u-d), mul_div_assoc d (u-d),
    mul_div_assoc M ((u-d)^2), pow_two (u-d), mul_div_assoc (u-d) (u-d)]
  change (1-(d*v)^2)*M+(2*(M*v)-(M*v)^2)*u+2*(1-M*v+M*v*(d*v))*d =
    M+2*d+M*((u-d)*v)
  have aux := congrArg (fun w : ℝ => M*v*w) hv
  linarith only [aux]

theorem regular (hm : 0 < M) (hk : 0 < M*u-d^2)
    (hb : M+2*d+M*(u-d)^2/(M*u-d^2) ≤ 4*m) :
    ∀ r t z, 0 ≤ Q M u d m r t z := by
  intro r t z
  apply nonneg_of_mul_nonneg_right _ (mul_pos hm hk)
  rw [split]
  have hp : M*(u-d)^2/(M*u-d^2) ≤ 4*m-M-2*d := by linarith
  have hg : 0 ≤ (M*u-d^2)*(4*m-M-2*d)-M*(u-d)^2 := by
    linarith [(div_le_iff₀ hk).mp hp]
  exact add_nonneg
    (add_nonneg (mul_nonneg hk.le (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hm.le hg) (sq_nonneg _))

theorem singular (hm : 0 < M) (hd : 0 ≤ d) (hu : d ≤ u) (hb : u ≤ M)
    (he : M*u-d^2 = 0) : u = d ∧ (d = 0 ∨ d = M) := by
  have hdM : d ≤ M := hu.trans hb
  have h : M*(u-d) ≤ 0 := by nlinarith
  have hv : u ≤ d := by nlinarith
  have heq : u = d := le_antisymm hv hu
  exact ⟨heq, or_iff_not_imp_left.mpr fun hn => by
    have h' : 0 < d := lt_of_le_of_ne hd (Ne.symm hn)
    nlinarith⟩

theorem finite (hm : 0 < M) (hd : 0 ≤ d) (hu : d ≤ u) (hb : u ≤ M) :
    (∀ r t z, 0 ≤ Q M u d m r t z) ↔
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1, cost M u d t z ≤ 4*m) := by
  constructor
  · intro h t _ z _
    have h' := h 1 (-t) z
    rw [test] at h'
    linarith
  · intro h
    by_cases hk : 0 < M*u-d^2
    · obtain ⟨ht,hz⟩ := maxPoint M u d hm hd hu hb hk
      have h' := h _ ht _ hz
      rw [attained M u d hk] at h'
      exact regular M u d m hm hk h'
    · have he : M*u-d^2 = 0 := by nlinarith
      have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
      have h' := h _ h0 _ h0
      unfold cost at h'
      obtain ⟨e,ho⟩ := singular M u d hm hd hu hb he
      subst u
      intro r t z
      unfold Q
      rcases ho with ho|ho
      · subst d
        nlinarith [mul_nonneg (show 0 ≤ 4*m-M by linarith) (sq_nonneg r),
          mul_nonneg hm.le (sq_nonneg z)]
      · subst d
        nlinarith [mul_nonneg (show 0 ≤ 4*m-3*M by linarith) (sq_nonneg r),
          mul_nonneg hm.le (sq_nonneg (t+z))]

theorem increasing (t z : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 1-z^2 ∧ 0 ≤ 2*t-t^2 ∧ 0 ≤ 2*(1-t+t*z) := by
  obtain ⟨ht0,ht1⟩ := ht
  obtain ⟨hz0,hz1⟩ := hz
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem two_levels (b : ℝ) (hb : b < 1) (he : 4*b = 1+b+2*d) :
    0 < b-d := by linarith

theorem ten :
    cost 3 2 1 (3/5) (1/5) = 28/5 ∧
    (1:ℝ)-1/3-(1/2)/3 = 1/2 ∧ (1:ℝ)-1/3 = 2/3 := by
  unfold cost
  norm_num

-- Each summand may use a different active label and witness.
theorem redundant {ι : Type} (I : Finset ι) (w g a p : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hp : ∀ i ∈ I, 0 ≤ p i)
    (h : ∀ i ∈ I, 0 ≤ 4*g i-a i-2*p i) :
    0 ≤ ∑ i ∈ I, w i * (4*g i-a i) := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hw i hi) (by linarith [h i hi,hp i hi])

#print axioms redundant
#print axioms split
#print axioms test
#print axioms maxPoint
#print axioms attained
#print axioms regular
#print axioms singular
#print axioms finite
#print axioms increasing
#print axioms two_levels
#print axioms ten
end Opposed
