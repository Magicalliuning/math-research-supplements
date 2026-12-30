import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace UpperReduction

theorem control {F : Type*} [Field F] (u w z c p f g : F)
    (h : u*w+c+p*f=0) (hb : z+c+p*g=0) (hw : w ≠ 0) :
    u = z / w + p*(g-f)/w := by
  rw [← add_div]
  apply (eq_div_iff hw).2
  linear_combination h - hb

theorem unitWitness {F : Type*} [Field F] (u w c : F) (hc : c ≠ 0)
    (h : u*w+c=0) : w ≠ 0 ∧ u ≠ 0 := by
  constructor
  · intro he
    apply hc
    simpa [he] using h
  · intro he
    apply hc
    simpa [he] using h

theorem upperFactor {F : Type*} [Field F] (t c : F) (ht : t ≠ 0)
    (n v f : ℤ) :
    c*t^v/t^f = t^(n-f)*(c*t^(v-n)) := by
  rw [mul_div_assoc, ← zpow_sub₀ ht, mul_left_comm, ← zpow_add₀ ht]
  congr 2
  omega

theorem deleteConstant {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (x : F) (c : ι → F) (e : ι → ℕ) (n : ℕ)
    (h : x^n + ∑ i ∈ s, c i * x^(e i) = 0) (hx : x ≠ 0) :
    ∃ i ∈ s, c i ≠ 0 := by
  by_contra! hn
  have hz : ∑ i ∈ s, c i * x^(e i) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hn i hi,zero_mul])
  rw [hz,add_zero] at h
  exact pow_ne_zero n hx h

theorem absorb {x C M H l : ℝ} (hM : 0 < M)
    (hH : 0 ≤ H) (hl : 2*C*l ≤ M)
    (h : M*H ≤ C*(l*H+M*x)) : H ≤ 2*C*x := by
  apply le_of_mul_le_mul_left _ hM
  nlinarith [mul_le_mul_of_nonneg_right hl hH]

theorem radicalMass (w M L d : ℝ) (hd : d > 0)
    (hw : d*M ≤ 2*w) (hL : 20 ≤ d*L) (hm : 0 < M) :
    d*M*L ≤ 4*(w*L-4*M) := by
  have hpos : 0 ≤ L := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hw hpos,mul_le_mul_of_nonneg_right hL hm.le]

theorem upperWidth (Q r l : ℕ) (hr : 1 ≤ r) (hQ : Q ≤ (12*l)^(r-1)) :
    Q*l ≤ (12*l)^r := by
  calc
    _ ≤ (12*l)^(r-1)*(12*l) := Nat.mul_le_mul hQ (by omega)
    _ = (12*l)^r := by rw [← pow_succ, Nat.sub_add_cancel hr]

theorem oneMark {ι : Type*} [Fintype ι] (f : ι → ℤ) (t : ℤ)
    (e : ι → ℕ) (n : ℕ) (he : ∀ i, e i ≤ n) :
    (∑ i, f i*t^(e i)*t^(n-e i)) = (∑ i, f i) * t^n := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le (he i)]

theorem combined (k I J D : ℕ) (hk : k = 1+I+J)
    (hi : 2 ≤ I) (hj : 3*D+1 ≤ J) : 3*D+4 ≤ k := by omega

end UpperReduction
#print axioms UpperReduction.control
#print axioms UpperReduction.unitWitness
#print axioms UpperReduction.upperFactor
#print axioms UpperReduction.deleteConstant
#print axioms UpperReduction.absorb
#print axioms UpperReduction.radicalMass
#print axioms UpperReduction.upperWidth
#print axioms UpperReduction.oneMark
#print axioms UpperReduction.combined
