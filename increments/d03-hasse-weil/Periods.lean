import TwoPrime

/-!
# Gluing in the presence of additional local polynomials

The first corrected numerator may have zeros away from the real axis even
on the far left. We need only that all but finitely many translates of a
given point avoid them. This includes any finite collection of local
polynomials supported away from the first auxiliary prime.
-/

namespace TwoPrime

open Complex Polynomial Filter

noncomputable def phase (p : ℕ) (z : ℂ) : ℂ := exp (-z * (Real.log p : ℂ))

noncomputable def offset (p n : ℕ) : ℂ :=
  -(((n : ℝ) * (2 * Real.pi) / Real.log p : ℝ) : ℂ) * I

@[simp] theorem offset_re (p n : ℕ) : (offset p n).re = 0 := by
  rw [offset, mul_I_re, neg_im, ofReal_im, neg_zero, neg_zero]

theorem phase_period {p : ℕ} (hp : p.Prime) (z : ℂ) (n : ℕ) :
    phase p (z + offset p n) = phase p z := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨(n : ℤ), ?_⟩
  have e := congrArg Complex.ofReal
    (div_mul_cancel₀ ((n : ℝ) * (2 * Real.pi)) hl.ne')
  unfold offset
  push_cast at e ⊢
  linear_combination I * e

theorem log_independent {p q n : ℕ} (hp : p.Prime) (hq : 1 < q) (ha : ¬ p ∣ q)
    (hn : 0 < n) (k : ℤ) (h : (n : ℝ) * Real.log q = k * Real.log p) : False := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hk : 0 < k := by
    have hr : (0 : ℝ) < k := pos_of_mul_pos_left (h ▸ mul_pos (Nat.cast_pos.mpr hn) hlq) hlp.le
    exact_mod_cast hr
  have hk' : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  have hp0 := hp.pos
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  have he : (q : ℝ) ^ n = (p : ℝ) ^ k.toNat := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow, hk', h]
  have hh : q ^ n = p ^ k.toNat := by exact_mod_cast he
  apply ha
  apply hp.dvd_of_dvd_pow (n := n)
  rw [hh]
  exact dvd_pow_self p (by omega)

theorem injective_phase {p q : ℕ} (hp : p.Prime) (hq : 1 < q) (ha : ¬ p ∣ q) (z : ℂ) :
    Function.Injective (fun n : ℕ => phase q (z + offset p n)) := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hπ := Real.pi_pos
  let r (n : ℕ) : ℝ := n * (2 * Real.pi) / Real.log p
  have hr (n : ℕ) : r n * Real.log p = n * (2 * Real.pi) :=
    div_mul_cancel₀ _ hl.ne'
  have sep {m n : ℕ} (hmn : m < n)
      (eq : phase q (z + offset p n) = phase q (z + offset p m)) : False := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
    have e : (r n - r m) * Real.log q = (k : ℝ) * (2 * Real.pi) := by
      have hi := congrArg Complex.im hk
      generalize Real.log q = a at hi ⊢
      change (-(z + -(r n : ℂ) * I) * (a : ℂ)).im =
        (-(z + -(r m : ℂ) * I) * (a : ℂ) + k * (2 * (Real.pi : ℂ) * I)).im at hi
      simp [Complex.mul_im, Complex.mul_re] at hi
      linarith
    apply log_independent hp hq ha (Nat.sub_pos_of_lt hmn) k
    rw [Nat.cast_sub hmn.le]
    apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linear_combination Real.log p * e - Real.log q * hr n + Real.log q * hr m
  intro m n he
  rcases lt_trichotomy m n with h | h | h
  · exact (sep h he.symm).elim
  · exact h
  · exact (sep h he).elim

theorem avoid_local {p q : ℕ} (hp : p.Prime) (hq : 1 < q) (ha : ¬ p ∣ q)
    {P : ℂ[X]} (hP : P ≠ 0) (z : ℂ) :
    ∀ᶠ n : ℕ in cofinite, P.eval (phase q (z + offset p n)) ≠ 0 := by
  classical
  have hf := P.roots.toFinset.finite_toSet.preimage (injective_phase hp hq ha z).injOn
  exact hf.eventually_cofinite_notMem.mono fun n h e =>
    h (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr e))

theorem avoid_axis {p : ℕ} (hp : p.Prime) (z : ℂ) :
    ∀ᶠ n : ℕ in cofinite, (z + offset p n).im ≠ 0 := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hπ := Real.pi_pos
  have hi : Function.Injective (fun n : ℕ => (z + offset p n).im) := by
    intro m n h
    simp only [offset, add_im, mul_I_im, neg_re, ofReal_re] at h
    have hm : (m : ℝ) * (2 * Real.pi) / Real.log p =
        (n : ℝ) * (2 * Real.pi) / Real.log p := by linarith
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      ((div_left_inj' hl.ne').mp hm))
  exact ((Set.finite_singleton (0 : ℝ)).preimage hi.injOn).eventually_cofinite_notMem

/-- An allowed error is entire and has only finitely many zeros on
each vertical progression of the indicated spacing. -/
def SparseZeros (p : ℕ) (E : ℂ → ℂ) : Prop :=
  Differentiable ℂ E ∧ ∀ z : ℂ, ∀ᶠ n in cofinite, E (z + offset p n) ≠ 0

/-- An extra finite product may multiply the corrected numerator.
Its factors need not satisfy any bound on their roots. -/
theorem glue_with_excess {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {f : ℂ → ℂ} {D B Q : ℂ[X]} {A G : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hG : Differentiable ℂ G) (hQ : Q ≠ 0)
    (hD : ∀ z : ℂ, 1/2 < z.re → D.eval (phase p z) ≠ 0)
    (hZ : ∀ z : ℂ, z.re ≤ 1/2 → ∀ᶠ n in cofinite, A (z + offset p n) ≠ 0)
    (h₁ : ∀ z : ℂ, 3/2 < z.re → D.eval (phase p z) * f z = B.eval (phase p z) * A z)
    (h₂ : ∀ z : ℂ, 3/2 < z.re → Q.eval (phase q z) * f z = G z) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = f z := by
  apply glue_quotients f (3/2)
  intro z
  have diff (P : ℂ[X]) (r : ℕ) : Differentiable ℂ (fun w => P.eval (phase r w)) :=
    P.differentiable.comp ((differentiable_id.neg.mul_const (Real.log r : ℂ)).cexp)
  by_cases h : 1/2 < z.re
  · exact ⟨fun s => B.eval (phase p s) * A s, fun s => D.eval (phase p s),
      (diff B p).mul hA, diff D p, hD z h, fun s hs => (h₁ s hs).symm⟩
  have ha : ¬p ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  obtain ⟨n, hn, hn'⟩ := ((hZ z (le_of_not_gt h)).and (avoid_local hp hq.one_lt ha hQ z)).exists
  let t := offset p n
  have shift : Differentiable ℂ (fun w : ℂ => w + t) := differentiable_id.add_const t
  refine ⟨fun w => G (w+t) * A w, fun w => Q.eval (phase q (w+t)) * A (w+t),
    (hG.comp shift).mul hA, ((diff Q q).comp shift).mul (hA.comp shift),
    mul_ne_zero hn' hn, fun s hs => ?_⟩
  have hst : 3/2 < (s+t).re := by simpa [t] using hs
  have eq := h₁ (s+t) hst
  rw [show phase p (s+t) = phase p s from phase_period hp s n] at eq
  dsimp only
  rw [← h₂ (s+t) hst]
  apply mul_left_cancel₀ (hD s (by linarith))
  linear_combination Q.eval (phase q (s+t)) * A s * eq -
    Q.eval (phase q (s+t)) * A (s+t) * h₁ s hs

end TwoPrime

#print axioms TwoPrime.injective_phase
#print axioms TwoPrime.avoid_local
#print axioms TwoPrime.avoid_axis
#print axioms TwoPrime.glue_with_excess
