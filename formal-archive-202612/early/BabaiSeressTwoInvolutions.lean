import BabaiSeressConjugateGrowth
import BabaiSeressQuarterSupport
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.Log

/-!
# 两个短对合的乘积何时给出许多不动点

令 `g = a*b`，其中 `a,b` 为对合。由 `a*g*a⁻¹ = g⁻¹` 可知，`a` 在每条与其
不动点相交的 `g` 轨道上作反射。故每条轨道至多含两个 `a` 的不动点。若 `a`
固定至少 `n/C` 点，则至少有 `n/(2C)` 个 `a` 的不动点落在长度至多
`4C` 的 `g` 轨道上。因此某个 `1 ≤ j ≤ 4C` 使 `g^j` 至少固定 `n/(8C²)` 个点。保留一个周期大于 `4C` 的点
保证 `g^j` 非恒等。该估计只使用给定的两个词。
-/

namespace BabaiSeressTwoInvolutions

open Finset Equiv Equiv.Perm MulAction BabaiSeressDiameterTransfer
  BabaiSeressConjugateGrowth BabaiSeressQuarterSupport

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem reflect_pow {a g : Perm X} (rev : a*g=g⁻¹*a) (j : ℕ) :
    a*g^j=(g^j)⁻¹*a := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      a*g^(j+1) = a*g*g^j := by rw [pow_succ', mul_assoc]
      _ = g⁻¹*(g^j)⁻¹*a := by rw [rev, mul_assoc, ih, ← mul_assoc]
      _ = (g^(j+1))⁻¹*a := by rw [pow_succ, mul_inv_rev]

omit [DecidableEq X] in
/-- The first `B` forward images of all long-period marked points are pairwise distinct. -/
theorem separated_long_starts {a g : Perm X} (rev : a*g=g⁻¹*a)
    {B : ℕ} (L : Finset X) (fixed : ∀ x ∈ L, a x = x)
    (period : ∀ x ∈ L, 2*B < Function.minimalPeriod (g : X → X) x) :
    L.card * B ≤ Fintype.card X := by
  classical
  let f (v : L × Fin B) := (g^v.2.val) (v.1.val)
  have inject : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    change (g^i.val) x.val = (g^j.val) y.val at h
    have shift {u v : L} {k l : Fin B} (hle : k.val ≤ l.val)
        (eq : (g^k.val) u.val = (g^l.val) v.val) : u = v ∧ k = l := by
      let t := l.val-k.val
      have plus : k.val+t = l.val := by dsimp [t]; omega
      have uv : u.val = (g^t) v.val := by
        apply (g^k.val).injective
        rw [← mul_apply, ← pow_add, plus]
        exact eq
      have e : (g^t) v.val = (g^t)⁻¹ v.val := by
        calc
          _ = a ((g^t) v.val) := by rw [← uv, fixed u.val u.2]
          _ = (g^t)⁻¹ (a v.val) := congrArg (fun p : Perm X => p v.val) (reflect_pow rev t)
          _ = _ := by rw [fixed v.val v.2]
      have ret : (g^(t+t)) v.val = v.val := by
        rw [pow_add, mul_apply, e]
        exact (g^t).apply_symm_apply _
      have div : Function.minimalPeriod (g : X → X) v.val ∣ t+t := by
        rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
        rw [Equiv.Perm.coe_pow] at ret
        exact ret
      have zero : t = 0 := by
        by_contra! ne
        have bound := Nat.le_of_dvd (show 0 < t+t by omega) div
        have := period v.val v.2
        have := l.isLt
        omega
      have kl : k = l := Fin.ext (by omega)
      exact ⟨Subtype.ext (by simpa [zero] using uv), kl⟩
    rcases le_total i.val j.val with hi | hi
    · exact Prod.ext (shift hi h).1 (shift hi h).2
    · exact (Prod.ext (shift hi h.symm).1 (shift hi h.symm).2).symm
  simpa using Fintype.card_le_of_injective _ inject

theorem many_fixed_by_bounded_power {a b : Perm X} (aa : a*a=1) (bb : b*b=1)
    {C : ℕ} (pos : 0 < C) (mass : Fintype.card X ≤ C*Fintype.card {x : X // a x=x})
    (nontrivial : ∀ j : ℕ, 0 < j → j ≤ 4*C → (a*b)^j ≠ 1) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 4*C ∧ (a*b)^j ≠ 1 ∧
      Fintype.card X ≤ 8*C^2 * Fintype.card {x : X // ((a*b)^j) x=x} := by
  classical
  let g := a*b
  let R (x : X) := Function.minimalPeriod (g : X → X) x
  let A := univ.filter (fun x : X => a x=x)
  let L := A.filter (fun x => 4*C < R x)
  have fixCount : Fintype.card {x : X // a x=x} = A.card := Fintype.card_subtype _
  have ai : a⁻¹ = a := (mul_eq_one_iff_inv_eq.mp aa)
  have bi : b⁻¹ = b := (mul_eq_one_iff_inv_eq.mp bb)
  have rev : a*g = g⁻¹*a := by simp [g, ← mul_assoc, bi, ai, mul_assoc b a, aa]
  have pack : L.card*(2*C) ≤ Fintype.card X :=
    separated_long_starts rev L (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      (fun x hx => by simpa [R, ← Nat.mul_assoc] using (mem_filter.mp hx).2)
  let T := A.filter (fun x => R x ≤ 4*C)
  have partition : T.card + L.card = A.card := by
    simpa [T, L, not_le] using A.card_filter_add_card_filter_not (fun x => R x ≤ 4*C)
  have mass' : Fintype.card X ≤ C*A.card := fixCount ▸ mass
  have half : Fintype.card X ≤ 2*C*T.card := by
    rw [← partition, Nat.mul_add] at mass'
    nlinarith only [pack, mass']
  have positive (x : X) : 0 < R x := Function.minimalPeriod_pos_of_mem_periodicPts
    (by rw [Function.injective_iff_periodicPts_eq_univ.mp (g.injective)]; exact Set.mem_univ _)
  let sizes := Finset.Icc 1 (4*C)
  have split : T.card = ∑ j ∈ sizes, (T.filter fun x => R x = j).card := by
    apply card_eq_sum_card_fiberwise
    intro x hx
    exact mem_Icc.mpr ⟨positive x, (mem_filter.mp hx).2⟩
  have existsBest : ∃ j ∈ sizes, T.card ≤ (4*C)*(T.filter fun x => R x=j).card := by
    by_contra! bad
    have sum := sum_lt_sum_of_nonempty (s := sizes) (show sizes.Nonempty from
      ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩) (fun j hj => bad j hj)
    have size : sizes.card = 4*C := by simp [sizes]
    rw [← mul_sum, ← split, sum_const, size, nsmul_eq_mul] at sum
    exact (lt_irrefl (4*C*T.card)) sum
  obtain ⟨j,hj,good⟩ := existsBest
  have inc : (T.filter fun x => R x=j) ⊆ univ.filter (fun x : X => (g^j) x=x) := by
    intro x hx
    have eq := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have d : R x ∣ j := eq ▸ dvd_refl _
    have f := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr d
    rw [Equiv.Perm.coe_pow]
    exact f
  obtain ⟨jp, jb⟩ := mem_Icc.mp hj
  refine ⟨j, jp, jb, nontrivial j jp jb, ?_⟩
  rw [Fintype.card_subtype]
  change Fintype.card X ≤ _ * (univ.filter fun x : X => (g^j) x=x).card
  have aug := good.trans (Nat.mul_le_mul_left _ (card_le_card inc))
  calc
    _ ≤ (2*C)*T.card := half
    _ ≤ (2*C)*((4*C)*_) := Nat.mul_le_mul_left _ aug
    _ = _ := by ring

/-- The two involutions can be conjugate by a word in the original generators.
Only the fixed-point count of the first one enters the estimate. -/
theorem fixed_points_of_conjugate_product {S : Set (alternatingGroup X)} {K L C : ℕ}
    {t h : alternatingGroup X} (ct : Short S K t) (ch : Short S L h)
    (sq : t*t=1) (pos : 0 < C)
    (mass : Fintype.card X ≤ C*Fintype.card {x : X // (t : Perm X) x=x})
    (ord : 4*C < orderOf ((t*(h*t*h⁻¹) : alternatingGroup X) : Perm X)) :
    ∃ c : alternatingGroup X, c ≠ 1 ∧ Short S ((4*C)*(2*K+2*L)) c ∧
      Fintype.card X ≤ 8*C^2 * Fintype.card {x : X // (c : Perm X) x=x} := by
  let b := h*t*h⁻¹
  let g := t*b
  have bb : b*b=1 := by
    change (h*t*h⁻¹)*(h*t*h⁻¹)=1
    rw [show (h*t*h⁻¹)*(h*t*h⁻¹) = h*(t*t)*h⁻¹ by group, sq]
    simp
  have test (j : ℕ) (hj : 0 < j) (jb : j ≤ 4*C) : (g : Perm X)^j ≠ 1 := by
    intro eq
    have lim := Nat.le_of_dvd hj (orderOf_dvd_of_pow_eq_one eq)
    exact (Nat.not_le_of_lt ord) (lim.trans jb)
  obtain ⟨j, _, jb, ne, fixed⟩ := many_fixed_by_bounded_power
    (a := (t : Perm X)) (b := (b : Perm X)) (congrArg Subtype.val sq)
    (congrArg Subtype.val bb) pos mass test
  have cg : Short S (2*K+2*L) g := short_mono (by omega) (short_mul ct
    (short_mul (short_mul ch ct) (short_inv ch)))
  have powers (k : ℕ) : Short S (k*(2*K+2*L)) (g^k) := by
    induction k with
    | zero => intro x; simp
    | succ k ih => simpa [pow_succ, Nat.succ_mul] using short_mul ih cg
  exact ⟨g^j, fun eq => ne (congrArg Subtype.val eq), short_mono
    (Nat.mul_le_mul_right _ jb) (powers j), fixed⟩

end BabaiSeressTwoInvolutions

#print axioms BabaiSeressTwoInvolutions.many_fixed_by_bounded_power
#print axioms BabaiSeressTwoInvolutions.fixed_points_of_conjugate_product
