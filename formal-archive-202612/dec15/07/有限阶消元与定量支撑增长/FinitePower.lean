import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace FinitePower
theorem radix {Q a b c d : ℕ} (hb : b < Q) (hd : d < Q)
    (he : Q*a+b = Q*c+d) : a = c ∧ b = d := by
  have ht := congrArg (fun x => x % Q) he
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd] at ht
  have hq : 0 < Q := Nat.zero_lt_of_lt hb
  have hh := congrArg (fun x => x / Q) he
  simp only [Nat.mul_add_div hq,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hd,Nat.add_zero] at hh
  exact ⟨hh,ht⟩

theorem monomialLength {N A Q r : ℕ} (hn : 1 ≤ N) (ha : 1 ≤ A) (hq : 1 ≤ Q)
    (hr : r ≤ N) : r*Q+r*Q^2+Q^2+r*A*Q^2 ≤ 8*N*A*Q^2 := by
  have h1 : r*Q ≤ N*A*Q^2 := Nat.mul_le_mul
    (hr.trans (Nat.le_mul_of_pos_right N ha)) (by nlinarith)
  have h2 := Nat.mul_le_mul_right (Q^2) (hr.trans (Nat.le_mul_of_pos_right N ha))
  have h3 : Q^2 ≤ N*A*Q^2 := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 := Nat.mul_le_mul_right (Q^2) (Nat.mul_le_mul_right A hr)
  nlinarith

theorem count {N A Q s r : ℕ} (hn : 1 ≤ N) (ha : 2 ≤ A) (hq : 1 ≤ Q)
    (hs : s ≤ N) (hr : r ≤ s) :
    A^(s-r)*(8*N*A*Q^2+1)^r < ((10*N*A)^N+1)*Q^(2*r) := by
  have hm : 8*N*A*Q^2+1 ≤ 10*N*A*Q^2 := by
    have hf : 0 < N*A*Q^2 := by positivity
    nlinarith
  have h0 : A ≤ 10*N*A := Nat.le_mul_of_pos_left _ (by omega)
  calc
    _ ≤ (10*N*A)^(s-r)*(10*N*A*Q^2)^r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h0 _) (Nat.pow_le_pow_left hm _)
    _ = (10*N*A)^s*Q^(2*r) := by
      rw [mul_pow (10*N*A) (Q^2), ← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
    _ < _ := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_succ_of_le (Nat.pow_le_pow_right (by positivity) hs)) (by positivity)

theorem powerGain {N J Q : ℕ} (hn : 1 ≤ N) (hj : 1 ≤ J) (hq : Q = 32*N*J^2) :
    2*N*Q+1 ≤ Q^2/J := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h1 : 2*N*J+1 ≤ Q := by
    rw [hq]
    have hx : N*J ≤ N*J^2 := Nat.mul_le_mul_left _ (by nlinarith)
    have hy : 0 < N*J := by positivity
    nlinarith
  have h2 : J ≤ Q := by
    have h3 : J ≤ N*J := Nat.le_mul_of_pos_left _ hn
    nlinarith
  nlinarith [Nat.mul_le_mul_right Q h1]

theorem heightGain {a N Q : ℕ} {T H : ℝ} (ht : 0 ≤ T)
    (ha : 2*N*Q+1 ≤ a) (hh : (a:ℝ)*T ≤ H+2*N*Q*T) : T ≤ H := by
  have h : (2:ℝ)*N*Q+1 ≤ a := by exact_mod_cast ha
  nlinarith

theorem perturbation {R : Type*} [CommRing R] [IsDomain R]
    (t w : R) (a : ℕ) (ht : t ≠ 0) (h : t^a*w = 0) : w = 0 :=
  (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)

theorem relationModulo {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Fintype ι] (W : Submodule K V) (v : ι → V)
    (h : Module.finrank K (V ⧸ W) < Fintype.card ι) :
    ∃ g : ι → K, (∃ i, g i ≠ 0) ∧ (∑ i, g i • v i) ∈ W := by
  classical
  have hx : ¬ LinearIndependent K (fun i => W.mkQ (v i)) :=
    fun h' => h.not_ge h'.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff] at hx
  push Not at hx
  obtain ⟨g,hg,i,hi⟩ := hx
  refine ⟨g,⟨i,hi⟩,?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change W.mkQ (∑ i, g i • v i) = 0
  simpa only [map_sum,map_smul] using
    (show ∑ i, g i • W.mkQ (v i) = 0 from hg)

theorem quotientHeight {g u Q : ℕ} {h T : ℝ} (hu : 0 < u)
    (hh : 0 ≤ h) (hT : (u : ℝ)*h ≤ T) :
    ((Q*g%u : ℕ) : ℝ)*h ≤ T := by
  have hw : ((Q*g%u : ℕ) : ℝ) ≤ u := by exact_mod_cast (Nat.mod_lt (Q*g) hu).le
  exact (mul_le_mul_of_nonneg_right hw hh).trans hT

end FinitePower
#print axioms FinitePower.radix
#print axioms FinitePower.monomialLength
#print axioms FinitePower.count
#print axioms FinitePower.powerGain
#print axioms FinitePower.heightGain
#print axioms FinitePower.perturbation
#print axioms FinitePower.relationModulo
#print axioms FinitePower.quotientHeight
