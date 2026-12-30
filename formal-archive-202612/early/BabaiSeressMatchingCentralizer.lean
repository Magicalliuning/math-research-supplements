import BabaiSeressInvolutionGenerators

/-!
# 中心化子在对合轨道上的重合

若 `w` 与对合 `t` 交换，在至少四分之三的点上 `w x` 属于 `{x,t x}`，
则 `w²` 在这些点上恒等。若 `w²=1`，则 `w`、`tw` 都是对合，两者的
不动点合起来覆盖这些点。排除 `w=1,t` 后，两种情况都给出非平凡的词。
-/

namespace BabaiSeressMatchingCentralizer

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem fixed_add_support (p : Perm X) :
    (univ.filter (fun x : X => p x=x)).card+p.support.card=Fintype.card X := by
  classical
  simpa [support] using univ.card_filter_add_card_filter_not (fun x : X => p x=x)

theorem quarter_or_dense_of_orbit_agreement {S : Set (alternatingGroup X)} {T K : ℕ}
    {t w : alternatingGroup X} (tc : Short S T t) (wc : Short S K w)
    (tt : t*t=1) (comm : Commute w t) (nw : w≠1) (other : w≠t)
    (agree : Finset X) (many : 3*Fintype.card X ≤ 4*agree.card)
    (covers : ∀ x ∈ agree, (w : Perm X) x=x ∨ (w : Perm X) x=(t : Perm X) x) :
    ∃ z : alternatingGroup X, z≠1 ∧ Short S (2*(K+T)) z ∧
      (4*(z : Perm X).support.card ≤ Fintype.card X ∨
        z*z=1 ∧ 4*(z : Perm X).support.card+Fintype.card X ≤ 4*Fintype.card X) := by
  classical
  let p : Perm X := w
  let a : Perm X := t
  have flip (x : X) : a (a x)=x := congrArg (fun g : alternatingGroup X => (g : Perm X) x) tt
  have exchange (x : X) : p (a x)=a (p x) :=
    congrArg (fun g : alternatingGroup X => (g : Perm X) x) comm.eq
  by_cases invol : w*w=1
  · let A := univ.filter (fun x : X => p x=x)
    let B := univ.filter (fun x : X => (a*p) x=x)
    have sub : agree ⊆ A ∪ B := by
      intro x hx
      rcases covers x hx with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(congrArg a h).trans (flip x)⟩)
    have card := (card_le_card sub).trans (card_union_le ..)
    by_cases larger : B.card ≤ A.card
    · have count : A.card+p.support.card=Fintype.card X := fixed_add_support p
      exact ⟨w,nw,short_mono (by omega) wc,Or.inr ⟨invol,by change 4*p.support.card+_ ≤ _; omega⟩⟩
    · have count : B.card+(a*p).support.card=Fintype.card X := fixed_add_support (a*p)
      have nz : t*w≠1 := by
        intro eq
        exact other ((mul_eq_one_iff_inv_eq.mp eq).symm.trans (mul_eq_one_iff_inv_eq.mp tt))
      have sq : (t*w)*(t*w)=1 := by
        calc
          _ = t*(w*t)*w := by group
          _ = (t*t)*(w*w) := by rw [comm.eq]; group
          _ = 1 := by rw [tt,invol,mul_one]
      exact ⟨t*w,nz,short_mono (by omega) (short_mul tc wc),Or.inr ⟨sq,by
        change 4*(a*p).support.card+_ ≤ _; omega⟩⟩
  · have fixed : agree ⊆ univ.filter (fun x : X => (p*p) x=x) := by
      intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change p (p x)=x
      rcases covers x hx with h|h
      · change p x=x at h
        rw [h,h]
      · change p x=a x at h
        rw [h,exchange,h,flip]
    have bound := card_le_card fixed
    have count := fixed_add_support (p*p)
    exact ⟨w*w,invol,short_mono (by omega) (short_mul wc wc),Or.inl (by
      change 4*(p*p).support.card ≤ _; omega)⟩

/-- Agreement of the projections of two centralizing words on the
two-point orbits suffices. Their difference still fixes the marked point. -/
theorem quarter_or_dense_of_projection {S : Set (alternatingGroup X)} {K T : ℕ}
    {t u v : alternatingGroup X} (tc : Short S T t) (uc : Short S K u) (vc : Short S K v)
    (tt : t*t=1) (ut : Commute u t) (vt : Commute v t) (diff : u≠v)
    (x₀ : X) (moved : (t : Perm X) x₀≠x₀) (ux : (u : Perm X) x₀=x₀)
    (vx : (v : Perm X) x₀=x₀)
    (agree : Finset X) (many : 3*Fintype.card X ≤ 4*agree.card)
    (covers : ∀ x ∈ agree, (v : Perm X) x=(u : Perm X) x ∨
      (v : Perm X) x=(t : Perm X) ((u : Perm X) x)) :
    ∃ z : alternatingGroup X, z≠1 ∧ Short S (2*((K+K)+T)) z ∧
      (4*(z : Perm X).support.card ≤ Fintype.card X ∨
        z*z=1 ∧ 4*(z : Perm X).support.card+Fintype.card X ≤ 4*Fintype.card X) := by
  let w := u⁻¹*v
  have comm : Commute w t := ut.inv_left.mul_left vt
  have ne : w≠1 := by
    intro h
    exact diff (inv_mul_eq_one.mp h)
  have other : w≠t := by
    intro h
    apply moved
    calc
      (t : Perm X) x₀ = (w : Perm X) x₀ := congrArg (fun g : alternatingGroup X => (g : Perm X) x₀) h.symm
      _ = x₀ := by
        apply (u : Perm X).injective
        change (u : Perm X) ((u : Perm X)⁻¹ ((v : Perm X) x₀))=(u : Perm X) x₀
        exact ((u : Perm X).apply_symm_apply _).trans (vx.trans ux.symm)
  refine quarter_or_dense_of_orbit_agreement tc (short_mul (short_inv uc) vc)
    tt comm ne other agree many ?_
  intro x hx
  rcases covers x hx with same|flipped
  · left
    change (u : Perm X)⁻¹ ((v : Perm X) x)=x
    rw [same]
    exact (u : Perm X).symm_apply_apply _
  · right
    apply (u : Perm X).injective
    change (u : Perm X) ((u : Perm X)⁻¹ ((v : Perm X) x))=(u : Perm X) ((t : Perm X) x)
    exact ((u : Perm X).apply_symm_apply _).trans (flipped.trans
      (congrArg (fun g : alternatingGroup X => (g : Perm X) x) ut.eq.symm))

/-- If `t` preserves the long cycle of `w` through `x`, a power correction
fixes that entire cycle. The common marked point witnesses nonidentity. -/
theorem fixed_long_orbit {S : Set (alternatingGroup X)} {t w : alternatingGroup X} {T K : ℕ}
    (tc : Short S T t) (wc : Short S K w) (comm : Commute t w)
    (x₀ : X) (moved : (t : Perm X) x₀≠x₀) (fixed : (w : Perm X) x₀=x₀)
    (x : X) (j : ℕ) (along : (t : Perm X) x=((w : Perm X)^j) x) :
    ∃ z : alternatingGroup X, z≠1 ∧ Short S (K*j+T) z ∧
      Function.minimalPeriod ((w : Perm X) : X → X) x ≤ Fintype.card {y : X // (z : Perm X) y=y} := by
  let z := (w^j)⁻¹*t
  let p : Perm X := w
  have powers (e : ℕ) : Short S (K*e) (w^e) := by
    induction e with
    | zero => intro y; simp
    | succ e ih => simpa [pow_succ,Nat.mul_succ] using short_mul ih wc
  have base (e : ℕ) : (p^e) x₀=x₀ := by
    induction e with
    | zero => rfl
    | succ e ih => rw [pow_succ',mul_apply,ih]; exact fixed
  have ne : z≠1 := by
    intro eq
    have same : w^j=t := inv_mul_eq_one.mp eq
    exact moved ((congrArg (fun g : alternatingGroup X => (g : Perm X) x₀) same.symm).trans (base j))
  have zx : (z : Perm X) x=x := by
    change (p^j)⁻¹ ((t : Perm X) x)=x
    rw [along]
    exact (p^j).symm_apply_apply _
  have zw : Commute z w := (Commute.refl w).pow_left j |>.inv_left |>.mul_left comm
  let r := Function.minimalPeriod (p : X → X) x
  let f (i : Fin r) : {y : X // (z : Perm X) y=y} := ⟨(p^i.val) x, by
    have hit := congrArg (fun g : alternatingGroup X => (g : Perm X) x) (zw.pow_right i.val).eq
    exact hit.trans (congrArg (p^i.val) zx)⟩
  have inj : Function.Injective f := by
    intro i k eq
    have eval : (p^i.val) x=(p^k.val) x := congrArg Subtype.val eq
    rw [Perm.coe_pow,Perm.coe_pow] at eval
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt k.isLt eval)
  exact ⟨z,ne,short_mul (short_inv (powers j)) tc,by simpa [r] using Fintype.card_le_of_injective f inj⟩

end BabaiSeressMatchingCentralizer

#print axioms BabaiSeressMatchingCentralizer.quarter_or_dense_of_orbit_agreement
#print axioms BabaiSeressMatchingCentralizer.quarter_or_dense_of_projection
#print axioms BabaiSeressMatchingCentralizer.fixed_long_orbit
