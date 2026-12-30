import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Finset
namespace VisibleRows

theorem tower {K E F ι κ : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    [Fintype ι] [Fintype κ] (x : ι → E) (y : κ → F)
    (hx : LinearIndependent K x) (hy : LinearIndependent E y) :
    LinearIndependent K (fun p : ι × κ => algebraMap E F (x p.1) * y p.2) := by
  rw [Fintype.linearIndependent_iff] at *
  intro c hc p
  let a (j : κ) := ∑ i, c (i,j) • x i
  have ha : ∑ j, a j • y j = 0 := by
    rw [Fintype.sum_prod_type, sum_comm] at hc
    rw [← hc]
    apply sum_congr rfl
    intro j _
    unfold a
    rw [sum_smul]
    apply sum_congr rfl
    intro i _
    rw [smul_assoc,Algebra.smul_def (x i)]
  exact hx (fun i => c (i,p.2)) (hy a ha p.2) p.1

variable {F : Type*} [Field F]

theorem firstUnit (A B D X Y V : F) (ha : A ≠ 1) (hb : B ≠ 1)
    (hD : D = -B * (Y - A * X)) (hr : V * (Y - A * X + D) = 0)
    (hv : V ≠ 0) (hp : 1 - A + D = 0) : False := by
  have he := (mul_eq_zero.mp hr).resolve_left hv
  have hz : (1-B)*(Y-A*X) = 0 := by linear_combination he - hD
  have ht := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hb))
  rw [ht,mul_zero] at hD
  rw [hD,add_zero] at hp
  exact ha (sub_eq_zero.mp hp).symm

theorem nonzeroFactor (A B Z U R : F) (ha : A ≠ 1)
    (h : ((1-B)*Z+B)*U*R = 1-A) :
    (1-B)*Z+B ≠ 0 ∧ U ≠ 0 ∧ R ≠ 0 := by
  have hh : ((1-B)*Z+B)*U*R ≠ 0 := by rw [h]; exact sub_ne_zero.mpr (Ne.symm ha)
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).1,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hh).1).2,(mul_ne_zero_iff.mp hh).2⟩

theorem factor (A B X Y Z D L : F) (hd : D = -B*Y*(X-A))
    (hq : 1-A+D+L = 0) (hz : Z*(Y*(X-A)+D)+L = 0) :
    ((1-B)*Z+B)*Y*(X-A) = 1-A := by
  linear_combination hz - hq + (1-Z)*hd

theorem noTop (B Z D L : F) (hb : B ≠ 1) (hz : Z ≠ 0)
    (hd : D = -B*Z) (hr : Z + D + L = 0) : L ≠ 0 := by
  intro hl
  have h : (1-B)*Z = 0 := by linear_combination hr - hd - hl
  exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hb)) hz) h

theorem noBottom (A Y D L : F) (ha : A ≠ 1) (hy : Y ≠ 0)
    (hd : D = 0) (hr : Y - A*Y + D + L = 0) : L ≠ 0 := by
  intro hl
  have h : (1-A)*Y = 0 := by linear_combination hr - hd - hl
  exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha)) hy) h

theorem isolated {n e f : ℕ} (hf : f < e) (he : e < n) :
    n-f ≤ 2*(n-e) ∨ n-f ≤ 2*(e-f) := by omega

end VisibleRows
#print axioms VisibleRows.tower
#print axioms VisibleRows.firstUnit
#print axioms VisibleRows.nonzeroFactor
#print axioms VisibleRows.factor
#print axioms VisibleRows.noTop
#print axioms VisibleRows.noBottom
#print axioms VisibleRows.isolated
