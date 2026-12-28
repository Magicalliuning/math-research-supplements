import BabaiSeressColorPowers

/-! # Short exponents attaining a prescribed crossing count -/

namespace BabaiSeressCrossingValues

open Equiv Equiv.Perm Finset Function BabaiSeressLayerRepair
open scoped Classical

/-- A sum of periodic sequences is determined by its first observations up
to the sum of the periods. First differencing removes one period at a time. -/
private theorem propagate {I : Type*} (s : Finset I) (p : I → ℕ) (pos : ∀ i, 0<p i)
    (f : I → ℕ → ℚ) (per : ∀ i j, f i (j+p i)=f i j)
    (zero : ∀ j≤∑ i ∈ s, p i, (∑ i ∈ s, f i j)=0) : ∀ j, (∑ i ∈ s, f i j)=0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    let d (i : I) (j : ℕ) := f i (j+p a)-f i j
    have identity (j : ℕ) : (∑ i ∈ s, d i j)=
        (∑ i ∈ insert a s, f i (j+p a))-(∑ i ∈ insert a s, f i j) := by
      simp only [d,sum_sub_distrib,sum_insert ha,per]; ring
    have period (j : ℕ) : (∑ i ∈ insert a s, f i (j+p a))=∑ i ∈ insert a s, f i j := by
      apply sub_eq_zero.mp
      rw [←identity]
      apply ih d (fun i t => by simp only [d,Nat.add_right_comm t (p i) (p a),per])
      intro k hk
      rw [identity,zero,zero,sub_self] <;> rw [sum_insert ha] <;> omega
    intro j
    induction j using Nat.strong_induction_on with
    | h j hyp =>
      by_cases small : j<p a
      · apply zero; rw [sum_insert ha]; omega
      · have eq : j=j-p a+p a := by omega
        conv_lhs => rw [eq,period]
        exact hyp _ (by have := pos a; omega)

variable {X : Type*} [Fintype X]

/-- Any nonzero additive observation attained by a power in an arithmetic
progression is already attained, possibly with a different nonzero value,
within the first `|X|²+1` positions of that progression. -/
theorem short_nonzero (g : Perm X) (a b : ℕ) (F : X → X → ℚ)
    (hit : ∃ j, (∑ x, F x ((g^(a+b*j)) x))≠0) :
    ∃ j≤Fintype.card X^2, (∑ x, F x ((g^(a+b*j)) x))≠0 := by
  classical
  let p (x : X) := minimalPeriod (g : X → X) x
  let f (x : X) (j : ℕ) := F x ((g^(a+b*j)) x)
  have positive (x : X) : 0<p x := minimalPeriod_pos_of_mem_periodicPts (by
    rw [injective_iff_periodicPts_eq_univ.mp g.injective]; trivial)
  have per (x : X) (j : ℕ) : f x (j+p x)=f x j := by
    have fixed : (g^(b*p x)) x=x := by
      rw [Perm.coe_pow]; apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
      exact dvd_mul_left _ _
    simp only [f,Nat.mul_add,pow_add,mul_apply,fixed]
  have size : (∑ x, p x)≤Fintype.card X^2 := by
    simpa [sq] using sum_le_sum (s := (univ : Finset X))
      (fun x _ => (minimalPeriod_le_card : p x≤Fintype.card X))
  by_contra! no
  obtain ⟨j,bad⟩ := hit
  exact bad (propagate univ p positive f per (fun t ht => no t (ht.trans size)) j)

/-- With `k` exceptional crossing counts, any attainable value outside the
list occurs at a polynomially bounded exponent index. In particular the
exceptional list may consist of all observed counts except the minimum. -/
theorem hit_outside_list {C : Type*} [DecidableEq C] [Nonempty X] (r : X → C)
    (g : Perm X) (a b k : ℕ) (bad : Fin k → ℕ) (target : ℕ)
    (hit : ∀ i, (crossings r (g^(a+b*target))).card≠bad i) :
    ∃ j≤(Fintype.card X^k)^2, ∀ i, (crossings r (g^(a+b*j))).card≠bad i := by
  classical
  let Z := Fin k → X
  let h : Perm Z := Equiv.piCongrRight (fun _ => g)
  let t (x y : X) : ℚ := if r y≠r x then 1 else 0
  let F (x y : Z) : ℚ := ∏ i, (t (x i) (y i)-(bad i : ℚ)/Fintype.card X)
  have action (j : ℕ) (x : Z) (i : Fin k) : (h^j) x i=(g^j) (x i) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',pow_succ' g,mul_apply,mul_apply]; exact congrArg g ih
  have expand (j : ℕ) : (∑ x, F x ((h^j) x))=
      ∏ i, (((crossings r (g^j)).card : ℚ)-bad i) := by
    let w (i : Fin k) (x : X) := t x ((g^j) x)-(bad i : ℚ)/Fintype.card X
    have column (i : Fin k) : (∑ x, w i x)=((crossings r (g^j)).card : ℚ)-bad i := by
      have hn : (Fintype.card X : ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [w,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
        crossings,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,t]
      rw [mul_comm (Fintype.card X : ℚ),div_mul_cancel₀ _ hn]
    simp only [F,action,←column]
    exact (Fintype.prod_sum w).symm
  have witness : ∃ j, (∑ x, F x ((h^(a+b*j)) x))≠0 := by
    refine ⟨target,?_⟩; rw [expand]; apply Finset.prod_ne_zero_iff.mpr
    intro i _; exact sub_ne_zero.mpr (by exact_mod_cast hit i)
  obtain ⟨j,cost,avoid⟩ := short_nonzero h a b F witness
  rw [expand] at avoid
  refine ⟨j,by simpa [Z,Fintype.card_fun] using cost,fun i eq => ?_⟩
  exact (Finset.prod_ne_zero_iff.mp avoid i (mem_univ i)) (by rw [eq,sub_self])

end BabaiSeressCrossingValues

#print axioms BabaiSeressCrossingValues.short_nonzero
#print axioms BabaiSeressCrossingValues.hit_outside_list
