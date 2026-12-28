import BabaiSeressElementOrder
import Mathlib.Data.Nat.Log

/-!
# 缺少多不动点短幂时的循环型

若对所有 `1 ≤ e ≤ n`，非恒等幂 `g^e` 都至多固定 `F` 个点，且 `F² < n`，
则 `orderOf g ≤ n`。除了至多 `F * ⌊log₂ n⌋` 个点外，每个点所在的循环长度
恰为 `orderOf g`。后一条通过阶的不同素因子作并集估计，无需分解所有循环型。
-/

namespace BabaiSeressRegularPeriods

open Equiv Equiv.Perm Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable abbrev period (g : Perm X) (x : X) := Function.minimalPeriod (g : X → X) x
private abbrev fixed (g : Perm X) := Fintype.card {x : X // g x=x}

omit [Fintype X] [DecidableEq X] in
private theorem test (g : Perm X) (x : X) (j : ℕ) : period g x ∣ j ↔ (g^j) x=x := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Equiv.Perm.coe_pow]
  rfl

omit [DecidableEq X] in
private theorem period_pos (g : Perm X) (x : X) : 0 < period g x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (by
    rw [Function.injective_iff_periodicPts_eq_univ.mp g.injective]
    exact Set.mem_univ _)

private theorem period_le_fixed (g : Perm X) (x : X) : period g x ≤ fixed (g^(period g x)) := by
  classical
  let d := period g x
  have back : (g^d) x=x := (test g x d).mp (dvd_refl _)
  let f (i : Fin d) : {y : X // (g^d) y=y} :=
    ⟨(g^i.val) x, by
      rw [← mul_apply, ← pow_add, Nat.add_comm, pow_add, mul_apply, back]⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : (g^i.val) x = (g^j.val) x := congrArg Subtype.val e
    have step {u v : Fin d} (h : u.val < v.val) (eq : (g^u.val) x = (g^v.val) x) : False := by
      let t := v.val-u.val
      have plus : u.val+t = v.val := by dsimp [t]; omega
      have ret : (g^t) x=x := by
        apply (g^u.val).injective
        rw [← mul_apply, ← pow_add, plus]
        exact eq.symm
      have bound := Nat.le_of_dvd (show 0 < t by dsimp [t]; omega) ((test g x t).mpr ret)
      have := v.isLt
      dsimp [t,d] at *
      omega
    exact Fin.ext (by rcases lt_trichotomy i.val j.val with lt | e | gt
                      · exact (step lt eq).elim
                      · exact e
                      · exact (step gt eq.symm).elim)
  simpa using Fintype.card_le_of_injective f inj

theorem regular_periods_of_few_fixed (g : Perm X) {F : ℕ} (below : F^2 < Fintype.card X)
    (few : ∀ e : ℕ, 0 < e → e ≤ Fintype.card X → g^e ≠ 1 → fixed (g^e) ≤ F) :
    orderOf g ≤ Fintype.card X ∧
      (univ.filter (fun x : X => period g x ≠ orderOf g)).card ≤ F * Nat.log 2 (Fintype.card X) := by
  classical
  let n := Fintype.card X
  let M := orderOf g
  have hp := orderOf_pos g
  have ord : M ≤ n := by
    by_contra! huge
    have small (e : ℕ) (ep : 0 < e) (en : e ≤ n) : fixed (g^e) ≤ F :=
      few e ep en (fun eq => (Nat.not_le_of_lt huge) ((orderOf_le_of_pow_eq_one ep eq).trans en))
    have per (x : X) : period g x ≤ F := (period_le_fixed g x).trans
      (small _ (period_pos g x) Function.minimalPeriod_le_card)
    let J := Icc 1 F
    have split : n = ∑ e ∈ J, (univ.filter (fun x : X => period g x=e)).card :=
      card_eq_sum_card_fiberwise (fun x _ => mem_Icc.mpr ⟨period_pos g x, per x⟩)
    have nf : F ≤ n := by change F^2 < n at below; nlinarith
    have col (e : ℕ) (he : e ∈ J) : (univ.filter (fun x : X => period g x=e)).card ≤ F := by
      have sub : univ.filter (fun x : X => period g x=e) ⊆ univ.filter (fun x => (g^e) x=x) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (test g x e).mp ((mem_filter.mp hx).2 ▸ dvd_refl _)⟩
      apply (card_le_card sub).trans
      simpa only [fixed, Fintype.card_subtype] using small e (mem_Icc.mp he).1 ((mem_Icc.mp he).2.trans nf)
    have cap := sum_le_sum (s := J) (fun e he => col e he)
    rw [← split] at cap
    simp [J, ← sq] at cap
    omega
  have inc : univ.filter (fun x : X => period g x ≠ M) ⊆
      M.primeFactors.biUnion (fun p => univ.filter (fun x : X => (g^(M/p)) x=x)) := by
    intro x hx
    have dv := (test g x M).mpr (show (g^M) x=x by simp [M])
    obtain ⟨b, hb⟩ := dv
    have bp : 0 < b := by
      by_contra! z
      have : b=0 := by omega
      rw [this, mul_zero] at hb
      exact hp.ne' hb
    have not1 : b ≠ 1 := by
      rintro rfl
      exact (mem_filter.mp hx).2 (by simpa using hb.symm)
    obtain ⟨p, pr, dvd⟩ := Nat.exists_prime_and_dvd not1
    obtain ⟨k, hk⟩ := dvd
    have divide : p ∣ M := hb ▸ dvd_mul_of_dvd_right (show p ∣ b from ⟨k,hk⟩) _
    refine mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨pr, divide, hp.ne'⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    apply (test g x _).mp
    refine ⟨k, ?_⟩
    rw [hb, hk, mul_left_comm, Nat.mul_div_cancel_left _ pr.pos]
  have cap (p : ℕ) (hp' : p ∈ M.primeFactors) :
      (univ.filter (fun x : X => (g^(M/p)) x=x)).card ≤ F := by
    obtain ⟨pr, pd, _⟩ := Nat.mem_primeFactors.mp hp'
    have positive := Nat.div_pos (Nat.le_of_dvd hp pd) pr.pos
    have lt := Nat.div_lt_self hp pr.one_lt
    simpa only [fixed, Fintype.card_subtype] using few (M/p) positive (lt.le.trans ord)
      (fun eq => (Nat.not_le_of_lt lt) (orderOf_le_of_pow_eq_one positive eq))
  have num : M.primeFactors.card ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      _ = ∏ _p ∈ M.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ M.primeFactors, p := prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ M := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd _)
      _ ≤ _ := ord
  refine ⟨ord, (card_le_card inc).trans ((card_biUnion_le).trans ?_)⟩
  calc
    _ ≤ ∑ _p ∈ M.primeFactors, F := sum_le_sum cap
    _ = F*M.primeFactors.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ num

end BabaiSeressRegularPeriods

#print axioms BabaiSeressRegularPeriods.regular_periods_of_few_fixed
