import BabaiSeressRegularPeriods
import BabaiSeressConjugateGrowth

/-!
# 任意生成集上的不动点或对合生成集

若 `F² < n`，则或者有长至多 `n³` 的非恒等词固定多于 `F` 个点，或者有一个
长至多 `n³` 的对合 `t` 固定至多 `F` 个点，而且它的原共轭词长至多 `n²`
的共轭像已经生成 `A_n`。后一个生成集中的每个字母成本至多 `n³+2n²`。
证明只需在原生成集的有序点对作用图中把两个点互换。
-/

namespace BabaiSeressInvolutionGenerators

open Equiv Equiv.Perm BabaiSeressDiameterTransfer BabaiSeressConjugateGrowth BabaiSeressRegularPeriods

theorem fixed_or_involution_generators {n F : ℕ} (hn : 5 ≤ n) (below : F^2 < n)
    (S : Set (alternatingGroup (Fin n))) (gen : Subgroup.closure S = ⊤) :
    (∃ c : alternatingGroup (Fin n), c ≠ 1 ∧ Short S (n^3) c ∧ F <
      Fintype.card {x : Fin n // (c : Perm (Fin n)) x=x}) ∨
    ∃ t : alternatingGroup (Fin n), t ≠ 1 ∧ t*t=1 ∧ Short S (n^3) t ∧
      Fintype.card {x : Fin n // (t : Perm (Fin n)) x=x} ≤ F ∧
      ∃ T : Set (alternatingGroup (Fin n)), Subgroup.closure T = ⊤ ∧
        ∀ b ∈ T, Short S (n^3+2*n^2) b ∧ ∃ h, Short S (n^2) h ∧ b=h*t*h⁻¹ := by
  classical
  by_cases ok : ∃ c : alternatingGroup (Fin n), c ≠ 1 ∧ Short S (n^3) c ∧ F <
      Fintype.card {x : Fin n // (c : Perm (Fin n)) x=x}
  · exact Or.inl ok
  right
  push Not at ok
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have ad : a ≠ d := by simp [a,d]
  have bc : b ≠ c := by simp [b,c]
  have bd : b ≠ d := by simp [b,d]
  have cd : c ≠ d := by simp [c,d]
  let u : alternatingGroup (Fin n) := ⟨swap a b*swap c d,
    by simp [mem_alternatingGroup, ab, cd]⟩
  obtain ⟨g,cg,hit⟩ := short_transporter gen (a,b) u
  have x1 : (g : Perm (Fin n)) a=b :=
    (congrArg Prod.fst hit).trans (by simp [u, mul_apply, swap_apply_of_ne_of_ne ac ad])
  have x2 : (g : Perm (Fin n)) b=a :=
    (congrArg Prod.snd hit).trans (by simp [u, mul_apply, swap_apply_of_ne_of_ne bc bd])
  have cost : Short S (n^2) g := by simpa [sq] using cg
  have powers (e : ℕ) : Short S (n^2*e) (g^e) := by
    induction e with
    | zero => intro x; simp
    | succ e ih => simpa [Nat.mul_succ, pow_succ] using short_mul ih cost
  have cost' {e : ℕ} (he : e ≤ n) : Short S (n^3) (g^e) := by
    apply short_mono _ (powers e)
    rw [show n^3=n^2*n by ring]
    exact Nat.mul_le_mul_left _ he
  let p : Perm (Fin n) := g
  have M : orderOf p ≤ n := by
    apply (regular_periods_of_few_fixed p (F := F) (by simpa) ?_).1.trans (Fintype.card_fin n).le
    intro e _ en eneq
    exact ok (g^e) (fun eq => eneq (congrArg Subtype.val eq)) (cost' (by simpa using en))
  have double : 2 ∣ orderOf p := by
    let r := Function.minimalPeriod (p : Fin n → Fin n) a
    have periodic (j : ℕ) : r ∣ j ↔ (p^j) a=a := by
      rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Equiv.Perm.coe_pow]; rfl
    have dv : r ∣ 2 := (periodic 2).mpr (by simp [sq, mul_apply, p, x1, x2])
    have one : r ≠ 1 := by
      intro eq
      have h := (periodic 1).mp (eq ▸ dvd_refl _)
      exact ab (x1.symm.trans (by simpa [p] using h)).symm
    have eq := (Nat.dvd_prime Nat.prime_two).mp dv
    rw [← eq.resolve_left one]
    exact (periodic _).mpr (by simp)
  let e := orderOf p / 2
  let t := g^e
  have exactOrder : orderOf (t : Perm (Fin n)) = 2 := orderOf_pow_orderOf_div (orderOf_pos p).ne' double
  have ne : t ≠ 1 := by
    intro eq
    simp [eq] at exactOrder
  have sqt : t*t=1 := by
    apply Subtype.ext
    change (t : Perm (Fin n))*(t : Perm (Fin n))=1
    rw [← sq, ← exactOrder, pow_orderOf_eq_one]
  have tc : Short S (n^3) t := cost' ((Nat.div_le_self ..).trans M)
  let T := {b : alternatingGroup (Fin n) | ∃ h, Short S (n^2) h ∧ b=h*t*h⁻¹}
  have := alternatingGroup.isSimpleGroup (α := Fin n) (by simpa)
  have small : Nat.card (alternatingGroup (Fin n)) < 2^(n^2) := calc
    _ ≤ Nat.card (Perm (Fin n)) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = n.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    _ ≤ n^n := Nat.factorial_le_pow _
    _ < (2^n)^n := Nat.pow_lt_pow_left n.lt_two_pow_self (by omega)
    _ = _ := by rw [← pow_mul, sq]
  refine ⟨t, ne, sqt, tc, ok _ ne tc, T, short_conjugates_generate gen ne (n^2) small, ?_⟩
  rintro _ ⟨h,ch,rfl⟩
  exact ⟨short_mono (by omega) (short_mul (short_mul ch tc) (short_inv ch)), h, ch, rfl⟩

end BabaiSeressInvolutionGenerators

#print axioms BabaiSeressInvolutionGenerators.fixed_or_involution_generators
