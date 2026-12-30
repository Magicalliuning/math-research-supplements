import Mathlib

/-!
# Removing local corrections at two rational primes

Write uₚ(s) = exp(-s log p). A continuation of D(u₂) L as B(u₂) A
need not by itself give an entire L. We use a second, independently depleted
continuation Q(u₃) L = G. On the possible pole half-plane, a vertical
translate by an integral period of u₂ avoids both the zeros of Q(u₃)
and the exceptional real axis for A. This gives local quotients with
nonzero denominators, including at common zeros of the local polynomials.
No agreement of the two candidate factors at 2 is assumed.
-/


namespace TwoPrime
open Complex Polynomial Filter Topology

/-- Local quotients representing the same function on a right half-plane glue. -/
theorem glue_quotients (f : ℂ → ℂ) (c : ℝ)
    (h : ∀ z : ℂ, ∃ g d : ℂ → ℂ, Differentiable ℂ g ∧ Differentiable ℂ d ∧
      d z ≠ 0 ∧ ∀ s : ℂ, c < s.re → g s = d s * f s) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, c < s.re → L s = f s := by
  choose g d hg hd hn he using h
  have cross (x y : ℂ) : (fun s => g x s * d y s) = fun s => g y s * d x s := by
    have hx : AnalyticOnNhd ℂ (fun s => g x s * d y s) Set.univ :=
      fun z _ => ((hg x).mul (hd y)).analyticAt z
    have hy : AnalyticOnNhd ℂ (fun s => g y s * d x s) Set.univ :=
      fun z _ => ((hg y).mul (hd x)).analyticAt z
    apply hx.eq_of_eventuallyEq hy (z₀ := ((c + 1 : ℝ) : ℂ))
    have hm : ((c + 1 : ℝ) : ℂ) ∈ {z : ℂ | c < z.re} := by simp
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hm] with s hs
    rw [he x s hs, he y s hs]
    ring
  refine ⟨fun s => g s s / d s s, fun z => ?_, fun s hs => ?_⟩
  · apply (((hg z).analyticAt z).div ((hd z).analyticAt z) (hn z)).congr
    filter_upwards [((hd z).continuous.continuousAt (x := z)).eventually_ne (hn z)] with w hw
    exact (div_eq_div_iff hw (hn w)).2 (congrFun (cross z w) w)
  · change g s s / d s s = f s
    rw [he s s hs, mul_div_cancel_left₀ _ (hn s)]

/-- The logarithms of 2 and 3 have no nontrivial integral relation. -/
theorem log_indep {n : ℕ} (hn : 0 < n) (k : ℤ)
    (h : (n : ℝ) * Real.log 3 = k * Real.log 2) : False := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk : 0 < k := by
    have hk' : (0 : ℝ) < k := pos_of_mul_pos_left (h ▸ mul_pos (Nat.cast_pos.mpr hn) h₃) h₂.le
    exact_mod_cast hk'
  have hk' : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  have hp : (3 : ℝ) ^ n = 2 ^ k.toNat := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow, hk', h]
  have he : (3 : ℕ) ^ n = 2 ^ k.toNat := by exact_mod_cast hp
  have hd : 3 ∣ (2 : ℕ) ^ k.toNat := he ▸ dvd_pow_self _ hn.ne'
  exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- Translate by a period of 2⁻ˢ so that the new argument is nonreal
and the prescribed polynomial in 3⁻ˢ does not vanish. -/
theorem avoid_roots (Q : ℂ[X]) (hQ : Q ≠ 0) (z : ℂ) :
    ∃ t : ℂ, t.re = 0 ∧ (z + t).im ≠ 0 ∧
      Q.eval (exp (-(z + t) * (Real.log 3 : ℂ))) ≠ 0 ∧
      ∀ s : ℂ, exp (-(s + t) * (Real.log 2 : ℂ)) = exp (-s * (Real.log 2 : ℂ)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hπ := Real.pi_pos
  let r (n : ℕ) : ℝ := n * (2 * Real.pi) / Real.log 2
  let t (n : ℕ) : ℂ := -(r n : ℂ) * I
  have hr (n : ℕ) : r n * Real.log 2 = n * (2 * Real.pi) :=
    div_mul_cancel₀ _ h₂.ne'
  have per (n : ℕ) (s : ℂ) :
      exp (-(s + t n) * (Real.log 2 : ℂ)) = exp (-s * (Real.log 2 : ℂ)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨(n : ℤ), ?_⟩
    have e := congrArg Complex.ofReal (hr n)
    push_cast at e ⊢
    unfold t
    linear_combination I * e
  let u (n : ℕ) := exp (-(z + t n) * (Real.log 3 : ℂ))
  have sep {m n : ℕ} (hmn : m < n) (eq : u n = u m) : False := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
    have e : (r n - r m) * Real.log 3 = (k : ℝ) * (2 * Real.pi) := by
      have hi := congrArg Complex.im hk
      generalize Real.log 3 = a at hi ⊢
      simp [t, Complex.mul_im, Complex.mul_re] at hi
      linarith
    apply log_indep (Nat.sub_pos_of_lt hmn) k
    rw [Nat.cast_sub hmn.le]
    apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linear_combination Real.log 2 * e - Real.log 3 * hr n + Real.log 3 * hr m
  have hu : Function.Injective u := by
    intro m n he
    rcases lt_trichotomy m n with h | h | h
    · exact (sep h he.symm).elim
    · exact h
    · exact (sep h he).elim
  obtain ⟨v, ⟨n, rfl⟩, hv⟩ := Set.Infinite.exists_notMem_finset
    (Set.infinite_range_of_injective hu)
    (insert (exp (-((z.re : ℝ) : ℂ) * (Real.log 3 : ℂ))) Q.roots.toFinset)
  have ht : (t n).re = 0 := by simp [t]
  refine ⟨t n, ht, ?_, ?_, per n⟩
  · intro hz
    have e : z + t n = (z.re : ℂ) := by
      apply Complex.ext
      · simp [ht]
      · exact hz.trans (Complex.ofReal_im _).symm
    apply hv
    unfold u
    rw [e]
    exact Finset.mem_insert_self _ _
  · intro h
    exact hv (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hQ).mpr h)))

/-- The argument works for any right-half-plane function with two local
corrections, even when their vanishing loci intersect. -/
theorem remove_corrections (f : ℂ → ℂ) (D B Q : ℂ[X]) (A G : ℂ → ℂ)
    (c : ℝ) (hc : 1/2 ≤ c) (hA : Differentiable ℂ A) (hG : Differentiable ℂ G)
    (hQ : Q ≠ 0)
    (hD : ∀ s : ℂ, 1/2 < s.re → D.eval (exp (-s * (Real.log 2 : ℂ))) ≠ 0)
    (hz : ∀ s : ℂ, s.re ≤ 1/2 → s.im ≠ 0 → A s ≠ 0)
    (h₂ : ∀ s : ℂ, c < s.re → D.eval (exp (-s * (Real.log 2 : ℂ))) * f s =
      B.eval (exp (-s * (Real.log 2 : ℂ))) * A s)
    (h₃ : ∀ s : ℂ, c < s.re → Q.eval (exp (-s * (Real.log 3 : ℂ))) * f s = G s) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, c < s.re → L s = f s := by
  apply glue_quotients f c
  intro z
  have diff (P : ℂ[X]) (l : ℂ) :
      Differentiable ℂ (fun s : ℂ => P.eval (exp (-s * l))) :=
    P.differentiable.comp ((differentiable_id.neg.mul_const l).cexp)
  by_cases h : 1/2 < z.re
  · exact ⟨fun s => B.eval (exp (-s * (Real.log 2 : ℂ))) * A s,
      fun s => D.eval (exp (-s * (Real.log 2 : ℂ))), (diff B _).mul hA,
      diff D _, hD z h, fun s hs => (h₂ s hs).symm⟩
  obtain ⟨t, ht, hnr, hq, hp⟩ := avoid_roots Q hQ z
  have hne := hz (z + t) (by simpa [ht] using le_of_not_gt h) hnr
  have shift : Differentiable ℂ (fun s : ℂ => s + t) := differentiable_id.add_const t
  refine ⟨fun s => G (s + t) * A s,
    fun s => Q.eval (exp (-(s + t) * (Real.log 3 : ℂ))) * A (s + t),
    (hG.comp shift).mul hA, ((diff Q _).comp shift).mul (hA.comp shift),
    mul_ne_zero hq hne, fun s hs => ?_⟩
  have hst : c < (s + t).re := by simpa [ht] using hs
  have eq := h₂ (s + t) hst
  rw [hp s] at eq
  dsimp only
  rw [← h₃ (s + t) hst]
  apply mul_left_cancel₀ (hD s (hc.trans_lt hs))
  linear_combination
    Q.eval (exp (-(s + t) * (Real.log 3 : ℂ))) * A s * eq -
    Q.eval (exp (-(s + t) * (Real.log 3 : ℂ))) * A (s + t) * h₂ s hs


end TwoPrime


/-!
# Removing the archimedean factors in weight one

Here z denotes the classical variable and s = z - 1/2 the unitary variable.
The completion identity is imposed only for Re s > 1. The exceptional
prime is kept as a polynomial correction throughout.
-/

namespace TwoPrime

open Complex Polynomial

theorem inv_product_diff (μ : Multiset ℕ) :
    Differentiable ℂ (fun s : ℂ =>
      (μ.map fun k : ℕ => (Gammaℝ (s + (k : ℂ) / 2))⁻¹).prod) := by
  induction μ using Multiset.induction with
  | empty => simp [differentiable_const]
  | cons k μ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const ((k : ℂ) / 2))).mul ih

/-- Weight one. The correction B encodes the unknown factors above the
auxiliary prime, D the factors of the elliptic curve. The zero restriction
on the completed function is only needed to use the result at the first prime. -/
theorem strip_completion (f u : ℂ → ℂ) (D B : ℂ[X]) (N : ℝ) (hN : 0 < N)
    (μ : Multiset ℕ) (ξ : ℂ → ℂ) (hξ : Differentiable ℂ ξ)
    (hz : ∀ s : ℂ, ξ s = 0 → s.re = 1/2)
    (he : ∀ s : ℂ, 1 < s.re →
      B.eval (u (s + 1/2)) * ξ s =
        (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ) / 2)).prod *
          (D.eval (u (s + 1/2)) * f (s + 1/2))) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ z : ℂ, z.re ≤ 1/2 → z.im ≠ 0 → A z ≠ 0) ∧
      ∀ z : ℂ, 3/2 < z.re → D.eval (u z) * f z = B.eval (u z) * A z := by
  have hn : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN.ne'
  let a (s : ℂ) := ξ s * (N : ℂ) ^ (-(s / 2)) *
    (μ.map fun k : ℕ => (Gammaℝ (s + (k : ℂ) / 2))⁻¹).prod
  have ha : Differentiable ℂ a :=
    (hξ.mul (((differentiable_id.div_const 2).neg).const_cpow (Or.inl hn))).mul
      (inv_product_diff μ)
  refine ⟨fun z => a (z - 1/2), ha.comp (differentiable_id.sub_const _), ?_, ?_⟩
  · intro z hzr hzi
    let s := z - 1/2
    have hx : ξ s ≠ 0 := by
      intro h
      have := hz s h
      simp only [s, sub_re, div_ofNat_re, one_re] at this
      linarith
    change a s ≠ 0
    unfold a
    refine mul_ne_zero (mul_ne_zero hx (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))) ?_
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp h
    obtain ⟨n, hkn⟩ := Gammaℝ_eq_zero_iff.mp (inv_eq_zero.mp hk)
    apply hzi
    simpa [s, Complex.mul_im] using congrArg Complex.im hkn
  · intro z hzr
    let s := z - 1/2
    have hs : 1 < s.re := by
      simp only [s, sub_re, div_ofNat_re, one_re]
      linarith
    have e := he s hs
    rw [show s + 1/2 = z from sub_add_cancel _ _] at e
    let g := (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ) / 2)).prod
    have hg : g ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro h
      obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp h
      refine Gammaℝ_ne_zero_of_re_pos ?_ hk
      simp only [add_re, div_ofNat_re, natCast_re]
      exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hs) (by positivity)
    change D.eval (u z) * f z = B.eval (u z) *
      (ξ s * (N : ℂ) ^ (-(s / 2)) * (μ.map fun k : ℕ => (Gammaℝ (s + (k : ℂ)/2))⁻¹).prod)
    rw [Multiset.prod_map_inv, Complex.cpow_neg, ← mul_assoc, ← mul_assoc, e]
    have hp : (N : ℂ) ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn)
    change _ = (N : ℂ) ^ (s / 2) * g * _ * _ * g⁻¹
    field_simp

end TwoPrime

namespace TwoPrime
open Complex Polynomial

/-- A finite product of linear factors in p^(-fs), for varying positive
residue degrees f. This includes zero roots and multiplicities. -/
theorem local_polynomial {ι : Type*} (S : Finset ι) (d : ι → ℕ) (α : ι → ℂ)
    (p : ℝ) (hp : 1 < p) (hd : ∀ i ∈ S, 0 < d i)
    (ha : ∀ i ∈ S, ‖α i‖ ≤ Real.exp (d i * Real.log p / 2)) :
    ∃ D : ℂ[X], D.eval 0 = 1 ∧
      (∀ z : ℂ, D.eval (exp (-z * (Real.log p : ℂ))) =
        ∏ i ∈ S, (1 - α i * exp ((d i : ℂ) * (-z * (Real.log p : ℂ))))) ∧
      ∀ z : ℂ, 1/2 < z.re → D.eval (exp (-z * (Real.log p : ℂ))) ≠ 0 := by
  let D : ℂ[X] := ∏ i ∈ S, (1 - C (α i) * X ^ d i)
  have evalD (x : ℂ) : D.eval x = ∏ i ∈ S, (1 - α i * x ^ d i) := by
    simp [D, Polynomial.eval_prod]
  have e (z : ℂ) : D.eval (exp (-z * (Real.log p : ℂ))) =
      ∏ i ∈ S, (1 - α i * exp ((d i : ℂ) * (-z * (Real.log p : ℂ)))) := by
    simp only [evalD, Complex.exp_nat_mul]
  refine ⟨D, ?_, e, ?_⟩
  · rw [evalD]
    exact Finset.prod_eq_one fun i hi => by simp [(hd i hi).ne']
  · intro z hz
    rw [e]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hpos : 0 < (d i : ℝ) * Real.log p :=
      mul_pos (Nat.cast_pos.mpr (hd i hi)) (Real.log_pos hp)
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, Complex.norm_exp] at he
    have lt : Real.exp (d i * Real.log p / 2) *
        Real.exp (((d i : ℂ) * (-z * (Real.log p : ℂ))).re) < 1 := by
      rw [← Real.exp_add, Real.exp_lt_one_iff]
      simp [Complex.mul_re]
      linarith [mul_pos hpos (sub_pos.mpr hz)]
    exact (he.symm.not_lt ((mul_le_mul_of_nonneg_right (ha i hi)
      (Real.exp_pos _).le).trans_lt lt))

end TwoPrime

namespace TwoPrime
open Complex Polynomial

/-- Split off a finite set of places using actual convergent products. -/
theorem split_euler {ι : Type*} (S : Finset ι) (w : ι → ℂ) (x y : ℂ)
    (hall : HasProd (fun i => (w i)⁻¹) x)
    (haway : HasProd (fun i : {i // i ∉ S} => (w i.val)⁻¹) y)
    (hn : (∏ i ∈ S, w i) ≠ 0) :
    (∏ i ∈ S, w i) * x = y := by
  have e := hall.unique ((S.hasProd (fun i => (w i)⁻¹)).mul_compl haway)
  rw [e, Finset.prod_inv_distrib, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Polynomial in the classical variable p^(-z) representing the
unidentified local roots in the variable p^(-(z-1/2)). -/
theorem beta_polynomial (p : ℝ) (hp : 1 < p) (β : Multiset ℂ)
    (hb : ∀ a ∈ β, ‖a‖ ≤ 1) :
    ∃ B : ℂ[X], ∀ s : ℂ, 1 < s.re →
      B.eval (exp (-(s + 1/2) * (Real.log p : ℂ))) *
        (β.map fun a => (1 - a * (p : ℂ) ^ (-s))⁻¹).prod = 1 := by
  have hp' : 0 < p := lt_trans zero_lt_one hp
  have hn : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp'.ne'
  induction β using Multiset.induction with
  | empty => exact ⟨1, by simp⟩
  | cons a β ih =>
    obtain ⟨B, hB⟩ := ih fun b h => hb b (Multiset.mem_cons_of_mem h)
    refine ⟨(1 - C (a * exp ((Real.log p : ℂ) / 2)) * X) * B, fun s hs => ?_⟩
    have hpw : exp ((Real.log p : ℂ) / 2) * exp (-(s + 1/2) * (Real.log p : ℂ)) =
        (p : ℂ) ^ (-s) := by
      rw [← Complex.exp_add, Complex.cpow_def_of_ne_zero hn, ← ofReal_log hp'.le]
      congr 1
      ring
    have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.cpow_def_of_ne_zero hn, ← ofReal_log hp'.le,
        Complex.norm_exp, Real.exp_lt_one_iff]
      simp only [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re]
      exact mul_neg_of_pos_of_neg (Real.log_pos hp) (neg_neg_of_pos (lt_trans zero_lt_one hs))
    have hne : 1 - a * (p : ℂ) ^ (-s) ≠ 0 := by
      intro e
      have hm := congrArg norm (sub_eq_zero.mp e)
      rw [norm_one, norm_mul] at hm
      have le := mul_le_mul_of_nonneg_right (hb a (Multiset.mem_cons_self _ _))
        (norm_nonneg ((p : ℂ) ^ (-s)))
      rw [one_mul] at le
      exact hm.not_gt (le.trans_lt hnorm)
    rw [eval_mul, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_assoc a, hpw,
      Multiset.map_cons, Multiset.prod_cons, mul_mul_mul_comm, mul_inv_cancel₀ hne, hB s hs, one_mul]

end TwoPrime

#print axioms TwoPrime.strip_completion
#print axioms TwoPrime.local_polynomial
#print axioms TwoPrime.split_euler
#print axioms TwoPrime.beta_polynomial

/-!
# Retaining the missing Euler factors

The inputs mirror the weight-one case of HasseWeilWithTrueFactors in
constantterm/gln, plus the curve Euler product and local comparisons.
No equality between the beta factors and the excluded factors is needed.
-/

namespace TwoPrime
open Complex Polynomial

theorem from_depleted_product {ι τ : Type*}
    (p : ℝ) (hp : 1 < p) (f : ℂ → ℂ) (w : ι → ℂ → ℂ) (T : Finset ι)
    (S : Finset τ) (d : τ → ℕ) (α : τ → ℂ)
    (hd : ∀ i ∈ S, 0 < d i)
    (ha : ∀ i ∈ S, ‖α i‖ ≤ Real.exp (d i * Real.log p / 2))
    (hfinite : ∀ z : ℂ, 3/2 < z.re →
      (∏ i ∈ T, w i z) = ∏ i ∈ S, (1 - α i * exp ((d i : ℂ) * (-z * (Real.log p : ℂ)))))
    (heuler : ∀ z : ℂ, 3/2 < z.re → HasProd (fun i => (w i z)⁻¹) (f z))
    (N : ℝ) (hN : 0 < N) (μ : Multiset ℕ) (β : Multiset ℂ)
    (hb : ∀ a ∈ β, ‖a‖ ≤ 1) (ξ : ℂ → ℂ) (hξ : Differentiable ℂ ξ)
    (hz : ∀ s : ℂ, ξ s = 0 → s.re = 1/2)
    (hcompleted : ∀ s : ℂ, 1 < s.re → ∃ y : ℂ,
      HasProd (fun i : {i // i ∉ T} => (w i.val (s + 1/2))⁻¹) y ∧
      ξ s = (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ) / 2)).prod *
        (β.map fun a => (1 - a * (p : ℂ) ^ (-s))⁻¹).prod * y) :
    ∃ (D B : ℂ[X]) (A : ℂ → ℂ), D.eval 0 = 1 ∧ Differentiable ℂ A ∧
      (∀ z : ℂ, 1/2 < z.re → D.eval (exp (-z * (Real.log p : ℂ))) ≠ 0) ∧
      (∀ z : ℂ, z.re ≤ 1/2 → z.im ≠ 0 → A z ≠ 0) ∧
      ∀ z : ℂ, 3/2 < z.re →
        D.eval (exp (-z * (Real.log p : ℂ))) * f z =
          B.eval (exp (-z * (Real.log p : ℂ))) * A z := by
  obtain ⟨D, h0, evalD, hD⟩ := local_polynomial S d α p hp hd ha
  obtain ⟨B, hB⟩ := beta_polynomial p hp β hb
  let u (z : ℂ) := exp (-z * (Real.log p : ℂ))
  suffices ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ z : ℂ, z.re ≤ 1/2 → z.im ≠ 0 → A z ≠ 0) ∧
      ∀ z : ℂ, 3/2 < z.re → D.eval (u z) * f z = B.eval (u z) * A z by
    obtain ⟨A, hA, hne, he⟩ := this
    exact ⟨D, B, A, h0, hA, hD, hne, he⟩
  apply strip_completion f u D B N hN μ ξ hξ hz
  intro s hs
  obtain ⟨y, hy, he⟩ := hcompleted s hs
  let z := s + 1/2
  have hzr : 3/2 < z.re := by
    simp only [z, add_re, div_ofNat_re, one_re]
    linarith
  have hw : D.eval (u z) = ∏ i ∈ T, w i z := (evalD z).trans (hfinite z hzr).symm
  have hn : (∏ i ∈ T, w i z) ≠ 0 := hw ▸ hD z (by linarith)
  have ey : D.eval (u z) * f z = y := by
    rw [hw]
    exact split_euler T (fun i => w i z) _ _ (heuler z hzr) hy hn
  rw [he, ey]
  linear_combination
    ((N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ) / 2)).prod * y) * hB s hs

end TwoPrime

#print axioms TwoPrime.from_depleted_product
namespace TwoPrime

open Complex Polynomial

/-- The analytic data used at a single auxiliary prime p. The variable z
is classical, while the variable s = z - 1/2 in the completion is unitary.
T includes all places removed from the full Euler product. The finite set S
indexes the linear factors of their joint inverse local polynomial. -/
def WeightOneData (p : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ (ι τ : Type) (w : ι → ℂ → ℂ) (T : Finset ι)
    (S : Finset τ) (d : τ → ℕ) (α : τ → ℂ)
    (N : ℝ) (μ : Multiset ℕ) (β : Multiset ℂ) (ξ : ℂ → ℂ),
    (∀ i ∈ S, 0 < d i) ∧
    (∀ i ∈ S, ‖α i‖ ≤ Real.exp (d i * Real.log p / 2)) ∧
    (∀ z : ℂ, 3/2 < z.re →
      (∏ i ∈ T, w i z) = ∏ i ∈ S, (1 - α i * exp ((d i : ℂ) * (-z * (Real.log p : ℂ))))) ∧
    (∀ z : ℂ, 3/2 < z.re → HasProd (fun i => (w i z)⁻¹) (f z)) ∧
    0 < N ∧ (∀ a ∈ β, ‖a‖ ≤ 1) ∧ Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ s = 0 → s.re = 1/2) ∧
    ∀ s : ℂ, 1 < s.re → ∃ y : ℂ,
      HasProd (fun i : {i // i ∉ T} => (w i.val (s + 1/2))⁻¹) y ∧
      ξ s = (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ) / 2)).prod *
        (β.map fun a => (1 - a * (p : ℂ) ^ (-s))⁻¹).prod * y

theorem WeightOneData.corrected {f : ℂ → ℂ} {p : ℝ}
    (h : WeightOneData p f) (hp : 1 < p) :
    ∃ (D B : ℂ[X]) (A : ℂ → ℂ), D.eval 0 = 1 ∧ Differentiable ℂ A ∧
      (∀ z : ℂ, 1/2 < z.re → D.eval (exp (-z * (Real.log p : ℂ))) ≠ 0) ∧
      (∀ z : ℂ, z.re ≤ 1/2 → z.im ≠ 0 → A z ≠ 0) ∧
      ∀ z : ℂ, 3/2 < z.re →
        D.eval (exp (-z * (Real.log p : ℂ))) * f z =
          B.eval (exp (-z * (Real.log p : ℂ))) * A z := by
  obtain ⟨ι, τ, w, T, S, d, α, N, μ, β, ξ, hd, ha, hf, he, hN, hb, hξ, hz, hc⟩ := h
  exact from_depleted_product p hp f w T S d α hd ha hf he N hN μ β hb ξ hξ hz hc

/-- At one prime, a quotient gives a meromorphic extension. -/
theorem meromorphic_of_one {f : ℂ → ℂ} {p : ℝ} (hp : 1 < p) (h : WeightOneData p f) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = f s := by
  obtain ⟨D, B, A, _, hA, hD, _, he⟩ := h.corrected hp
  let u (s : ℂ) := exp (-s * (Real.log p : ℂ))
  have dp (P : ℂ[X]) : Differentiable ℂ (fun s => P.eval (u s)) :=
    P.differentiable.comp ((differentiable_id.neg.mul_const (Real.log p : ℂ)).cexp)
  refine ⟨fun s => B.eval (u s) * A s / D.eval (u s), fun z =>
    (((dp B).mul hA).analyticAt z).meromorphicAt.div
      (((dp D).analyticAt z).meromorphicAt), fun s hs => ?_⟩
  exact (div_eq_iff (hD s (by linarith))).2 ((he s hs).symm.trans (mul_comm _ _))

/-- Two independent depleted products give an entire extension, without
requiring the unknown correction at either prime to be the true factor. -/
theorem entire_of_pair {f : ℂ → ℂ} (h₂ : WeightOneData 2 f) (h₃ : WeightOneData 3 f) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3/2 < s.re → L s = f s := by
  obtain ⟨D, B, A, _, hA, hD, hz, he⟩ := h₂.corrected (by norm_num)
  obtain ⟨Q, C, H, h0, hH, _, _, hf⟩ := h₃.corrected (by norm_num)
  have hQ : Q ≠ 0 := by
    intro h
    simp [h] at h0
  have hC : Differentiable ℂ (fun s : ℂ => C.eval (exp (-s * (Real.log 3 : ℂ)))) :=
    C.differentiable.comp ((differentiable_id.neg.mul_const (Real.log 3 : ℂ)).cexp)
  exact remove_corrections f D B Q A (fun s => C.eval (exp (-s * (Real.log 3 : ℂ))) * H s)
    (3/2) (by norm_num) hA (hC.mul hH) hQ hD hz he hf

end TwoPrime

#print axioms TwoPrime.meromorphic_of_one
#print axioms TwoPrime.entire_of_pair
