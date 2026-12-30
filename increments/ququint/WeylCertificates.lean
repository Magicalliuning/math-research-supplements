import Global

/-!
# Fourier self-duality and a signed table for two ququints
Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh) and OpenAI Codex.
Extracted and corrected from the author's SymplecticGlobalDecomp and SymplecticDegree6
drafts with the Weyl conventions of Bipartite. Only the OMA statement and the published
R2 chain through Global are needed. See WeylMask.md for prior work and scope.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMask
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def χ (t : ZMod 5) : ℂ := ω ^ t.val

abbrev P4 := F2 × F2

/-- Canonical symplectic form on `P4`: `ω((u, v), (u', v')) = u · v' - v · u'`. -/
def symp (a b : P4) : ZMod 5 :=
  dot a.1 b.2 - dot a.2 b.1

def weylPow (ψ : F2 → ℂ) (a : P4) : ℝ :=
  ‖∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2

lemma symp_add_left (a b c : P4) : symp (a + b) c = symp a c + symp b c := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

lemma symp_add_right (a b c : P4) : symp a (b + c) = symp a b + symp a c := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

lemma symp_sub_left (a b c : P4) : symp (a - b) c = symp a c - symp b c := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring

lemma symp_sub_right (a b c : P4) : symp a (b - c) = symp a b - symp a c := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]; ring

lemma symp_self (a : P4) : symp a a = 0 := by
  simp only [symp, dot, Fin.sum_univ_two]; ring

lemma symp_antisymm (a b : P4) : symp b a = -symp a b := by
  simp only [symp, dot, Fin.sum_univ_two]; ring

lemma omega_pow_five_sg : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma norm_omega_sg : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma chi_add_sg (a b : ZMod 5) : χ (a + b) =
    χ a * χ b := by
  unfold χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five_sg, one_pow, one_mul]

lemma chi_zero_sg : χ 0 = 1 := by simp [χ]

lemma norm_chi_sg (a : ZMod 5) : ‖χ a‖ = 1 := by
  simp [χ, norm_omega_sg]

lemma star_chi_sg (a : ZMod 5) : star (χ a) = χ (-a) := by
  have h1 : χ a * star (χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_chi_sg]; simp
  have h2 : χ a * χ (-a) = 1 := by
    rw [← chi_add_sg, add_neg_cancel, chi_zero_sg]
  have hne : χ a ≠ 0 := by intro h0; have := norm_chi_sg a; simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma chi_ne_one_sg {a : ZMod 5} (ha : a ≠ 0) : χ a ≠ 1 := by
  unfold χ ω
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : (↑a.val / 5 : ℂ) = ↑k := by
    apply mul_right_cancel₀ hpi
    calc
      (↑a.val / 5 : ℂ) * (2 * ↑Real.pi * Complex.I)
          = ↑a.val * (2 * ↑Real.pi * Complex.I / 5) := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
  have heqR : (a.val : ℝ) / 5 = (k : ℝ) := by
    apply Complex.ofReal_injective; push_cast; exact heq
  have hmul : (a.val : ℤ) = 5 * k := by
    have : (a.val : ℝ) = (5 * k : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hlt : a.val < 5 := ZMod.val_lt a
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  omega

lemma sum_chi_zmod5_sg (a : ZMod 5) :
    (∑ t : ZMod 5, χ (a * t)) = if a = 0 then 5 else 0 := by
  split_ifs with ha
  · subst ha; simp [chi_zero_sg]
  · have hshift : χ a * (∑ t : ZMod 5, χ (a * t)) =
        ∑ t : ZMod 5, χ (a * t) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun t => ?_
      change χ a * χ (a * t) =
        χ (a * (t + 1))
      rw [mul_add, mul_one, chi_add_sg]; ring
    have hsub : (χ a - 1) * (∑ t : ZMod 5, χ (a * t)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (chi_ne_one_sg ha))

lemma sum_chi_dot_F2_sg (d : F2) :
    (∑ v : F2, χ (dot v d)) = if d = 0 then 25 else 0 := by
  have heq : (∑ v : F2, χ (dot v d)) =
      (∑ v0 : ZMod 5, χ (d 0 * v0)) *
      (∑ v1 : ZMod 5, χ (d 1 * v1)) := by
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : ZMod 5 × ZMod 5 ≃ F2 :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun v => by ext i; fin_cases i <;> rfl }
    refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
    simp only [e, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, chi_add_sg]
    ring_nf
  rw [heq, sum_chi_zmod5_sg, sum_chi_zmod5_sg]
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
  · have hd : d = 0 := by ext i; fin_cases i <;> assumption
    rw [if_pos h0, if_pos h1, if_pos hd]; norm_num
  · have hd : d ≠ 0 := fun h => h1 (by simp [h])
    rw [if_neg h1, mul_zero, if_neg hd]
  · have hd : d ≠ 0 := fun h => h0 (by simp [h])
    rw [if_neg h0, zero_mul, if_neg hd]
  · have hd : d ≠ 0 := fun h => h0 (by simp [h])
    rw [if_neg h0, zero_mul, if_neg hd]

lemma card_P4 : Fintype.card P4 = 625 := by
  simp [P4, F2, ZMod.card]
/-- Exact symplectic Fourier self-duality of `weylPow ψ`:
`∑ b : P4, χ (symp a b) * weylPow ψ b = 25 * weylPow ψ a`. -/
theorem symp_fourier_weylPow (ψ : F2 → ℂ) (a : P4) :
    (∑ b : P4, χ (symp a b) * (weylPow ψ b : ℂ)) =
    25 * (weylPow ψ a : ℂ) := by
  rcases a with ⟨u, v⟩
  rw [Fintype.sum_prod_type]
  have hpt (u' v' : F2) :
      χ (symp (u, v) (u', v')) * (weylPow ψ (u', v') : ℂ) =
      χ (-dot v u') *
        ∑ x : F2, ∑ y : F2,
          star (ψ (x + u')) * ψ x * ψ (y + u') * star (ψ y) *
            χ (dot v' (u + x - y)) := by
    have hwp : (weylPow ψ (u', v') : ℂ) =
        (∑ x : F2, star (ψ (x + u')) * χ (dot v' x) * ψ x) *
          star (∑ y : F2, star (ψ (y + u')) * χ (dot v' y) * ψ y) := by
      unfold weylPow
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rfl
    rw [hwp, star_sum, sum_mul, mul_sum]
    simp_rw [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [star_mul, star_mul, star_star, star_chi_sg]
    have hch : χ (symp (u, v) (u', v')) *
        χ (dot v' x) * χ (-dot v' y) =
        χ (-dot v u') * χ (dot v' (u + x - y)) := by
      rw [← chi_add_sg, ← chi_add_sg, ← chi_add_sg]; congr 1
      simp only [symp, dot, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply]; ring
    calc
      χ (symp (u, v) (u', v')) *
          (star (ψ (x + u')) * χ (dot v' x) * ψ x *
            (star (ψ y) * (χ (-dot v' y) * ψ (y + u'))))
          = (χ (symp (u, v) (u', v')) *
              χ (dot v' x) * χ (-dot v' y)) *
              (star (ψ (x + u')) * ψ x * ψ (y + u') * star (ψ y)) := by ring
      _ = χ (-dot v u') *
            (star (ψ (x + u')) * ψ x * ψ (y + u') * star (ψ y) *
              χ (dot v' (u + x - y))) := by rw [hch]; ring
  simp_rw [hpt, ← mul_sum]
  have hinner (u' : F2) :
      (∑ v' : F2, ∑ x : F2, ∑ y : F2,
        star (ψ (x + u')) * ψ x * ψ (y + u') * star (ψ y) *
          χ (dot v' (u + x - y))) =
      25 * ∑ x : F2, star (ψ (x + u')) * ψ x * ψ (x + u + u') * star (ψ (x + u)) := by
    rw [sum_comm]
    have h1 : (∑ x : F2, ∑ v' : F2, ∑ y : F2,
        star (ψ (x + u')) * ψ x * ψ (y + u') * star (ψ y) *
          χ (dot v' (u + x - y))) =
        ∑ x : F2, ∑ y : F2,
          star (ψ (x + u')) * ψ x * ψ (y + u') * star (ψ y) *
            (∑ v' : F2, χ (dot v' (u + x - y))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => by rw [← mul_sum]
    rw [h1, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [sum_chi_dot_F2_sg]
    rw [Finset.sum_eq_single (x + u)]
    · have hz : u + x - (x + u) = 0 := by abel
      rw [hz, if_pos rfl]; ring
    · intro y _ hne
      have hnz : u + x - y ≠ 0 := by
        intro h0
        have : y = x + u := by
          have := sub_eq_zero.mp h0
          rw [add_comm] at this; exact this.symm
        exact hne this
      rw [if_neg hnz, mul_zero]
    · intro h; exact absurd (mem_univ (x + u)) h
  simp_rw [hinner]
  have hreidx :
      (∑ u' : F2, χ (-dot v u') *
        (25 * ∑ x : F2, star (ψ (x + u')) * ψ x * ψ (x + u + u') * star (ψ (x + u)))) =
      25 * ((∑ x : F2, star (ψ (x + u)) * χ (dot v x) * ψ x) *
        star (∑ z : F2, star (ψ (z + u)) * χ (dot v z) * ψ z)) := by
    have hpull :
        (∑ u' : F2, χ (-dot v u') *
          (25 * ∑ x : F2, star (ψ (x + u')) * ψ x * ψ (x + u + u') * star (ψ (x + u)))) =
        25 * ∑ x : F2, ∑ u' : F2,
          χ (-dot v u') *
            (star (ψ (x + u')) * ψ x * ψ (x + u + u') * star (ψ (x + u))) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      rw [← mul_assoc, mul_comm (χ (-dot v u')) 25, mul_assoc, mul_sum]
    rw [hpull, star_sum, sum_mul]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun u' => ?_
    change χ (-dot v u') *
        (star (ψ (x + u')) * ψ x * ψ (x + u + u') * star (ψ (x + u))) =
      star (ψ (x + u)) * χ (dot v x) * ψ x *
        star (star (ψ (x + u' + u)) * χ (dot v (x + u')) * ψ (x + u'))
    rw [star_mul, star_mul, star_star, star_chi_sg]
    have hadd : x + u + u' = x + u' + u := by abel
    have hch : χ (-dot v u') =
        χ (dot v x) * χ (-dot v (x + u')) := by
      rw [← chi_add_sg]; congr 1
      simp only [dot, Fin.sum_univ_two, Pi.add_apply]; ring
    rw [hadd, hch]; ring
  rw [hreidx]
  congr 1
  unfold weylPow
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rfl

lemma weylPow_zero_eq_one (ψ : F2 → ℂ) (hn : IsNormalized ψ) : weylPow ψ 0 = 1 := by
  unfold weylPow
  have hs : (∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x) = 1 := by
    have hpt (x : F2) : star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      have hd : dot (0 : F2) x = 0 := by simp [dot]
      rw [add_zero, hd, ZMod.val_zero, pow_zero, mul_one, mul_comm, Complex.star_def,
        Complex.mul_conj', Complex.ofReal_pow]
    have hn' : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hn
    simp_rw [hpt, ← Complex.ofReal_sum, hn', Complex.ofReal_one]
  change ‖∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x‖ ^ 2 = 1
  rw [hs, norm_one, one_pow]

lemma sum_weylPow_all (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ b : P4, weylPow ψ b) = 25 := by
  have h := symp_fourier_weylPow ψ 0
  have h0 : ∀ b : P4, symp 0 b = 0 := fun b => by simp [symp, dot]
  simp_rw [h0, chi_zero_sg, one_mul, weylPow_zero_eq_one ψ hn, Complex.ofReal_one, mul_one] at h
  have hR := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.re_ofNat] at hR
  exact hR
lemma purity_eq_weylPow (ψ : F2 → ℂ) :
    25 * purity ψ = ∑ a : P4, weylPow ψ a ^ 2 := by
  unfold purity weylPow
  have heq : (∑ a : P4,
      (‖∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2) ^ 2) =
      ∑ u : F2, ∑ v : F2,
        ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [heq]; ring
lemma sum_chi_symp_P4 (c : P4) :
    (∑ r : P4, χ (symp r c)) = if c = 0 then 625 else 0 := by
  rw [Fintype.sum_prod_type]
  have heq : (∑ u : F2, ∑ v : F2, χ (symp (u, v) c)) =
      (∑ u : F2, χ (dot u c.2)) *
      (∑ v : F2, χ (dot v (-c.1))) := by
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← chi_add_sg]; congr 1
    simp only [symp, dot, Fin.sum_univ_two, Pi.neg_apply]; ring
  rw [heq, sum_chi_dot_F2_sg, sum_chi_dot_F2_sg]
  by_cases h2 : c.2 = 0 <;> by_cases h1 : -c.1 = 0
  · have hc1 : c.1 = 0 := neg_eq_zero.mp h1
    have hc : c = 0 := Prod.ext hc1 h2
    rw [if_pos h2, if_pos h1, if_pos hc]; norm_num
  · have hc : c ≠ 0 := fun h => h1 (by simp [h])
    rw [if_neg h1, mul_zero, if_neg hc]
  · have hc : c ≠ 0 := fun h => h2 (by simp [h])
    rw [if_neg h2, zero_mul, if_neg hc]
  · have hc : c ≠ 0 := fun h => h2 (by simp [h])
    rw [if_neg h2, zero_mul, if_neg hc]

lemma total (a : P4) :
    (∑ b : P4, χ (symp a b)) = if a = 0 then 625 else 0 := by
  have he (b : P4) : symp a b = symp b (-a) := by
    rw [symp_antisymm b a]
    simp only [symp, dot, Fin.sum_univ_two, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
    ring
  simp_rw [he, sum_chi_symp_P4, neg_eq_zero]

/-- Signed table equal to one at zero and to 1 - 25 r(a) elsewhere. -/
def signed (ψ : F2 → ℂ) (a : P4) : ℝ :=
  1 - 25 * weylPow ψ a + if a = 0 then 25 else 0

lemma signed_zero (ψ : F2 → ℂ) (hn : IsNormalized ψ) : signed ψ 0 = 1 := by
  norm_num [signed, weylPow_zero_eq_one ψ hn]

theorem signed_norm (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ a, signed ψ a ^ 2 = 15625 * purity ψ - 1200 := by
  have he (a : P4) : signed ψ a ^ 2 =
      625 * weylPow ψ a ^ 2 - 50 * weylPow ψ a + 1 - (if a = 0 then 575 else 0) := by
    by_cases h : a = 0
    · subst a; rw [signed_zero ψ hn, weylPow_zero_eq_one ψ hn, if_pos rfl]; norm_num
    · simp only [signed, if_neg h]; ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_weylPow_all ψ hn, ← purity_eq_weylPow, sum_const, card_univ, card_P4, nsmul_eq_mul]
  rw [Finset.sum_ite_eq', if_pos (mem_univ _)]
  ring

theorem signed_dual (ψ : F2 → ℂ) (a : P4) :
    ∑ b, (χ (symp a b)).re * signed ψ b = 25 * signed ψ a := by
  have hc := congrArg Complex.re (total a)
  have hr := congrArg Complex.re (symp_fourier_weylPow ψ a)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.im_ofNat, mul_zero, sub_zero, Complex.re_ofNat] at hr
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.re_ofNat, Complex.zero_re] at hc
  have he (b : P4) : (χ (symp a b)).re * signed ψ b =
      (χ (symp a b)).re - 25 * ((χ (symp a b)).re * weylPow ψ b) +
      (if b = 0 then 25 else 0) := by
    by_cases hb : b = 0
    · subst b; simp [signed, symp, dot, chi_zero_sg]
    · rw [signed, if_neg hb]; ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hr, hc]
  rw [Finset.sum_ite_eq', if_pos (mem_univ _), signed]
  split_ifs <;> ring

end
end QuquintMask

/-!
# A commutation penalty for any candidate set of small Weyl powers
Liuning Peng (@Magicalliuning) with OpenAI Codex. See WeylMask.md.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMask
noncomputable section

def ker (a b : P4) : ℝ := 1 - (χ (symp a b)).re

def penalty (Z : Finset P4) : ℝ := ∑ a ∈ Z, ∑ b ∈ Z, ker a b

def mass (ψ : F2 → ℂ) (Z : Finset P4) : ℝ :=
  ∑ a ∈ Z.erase 0, weylPow ψ a

def wave (Z : Finset P4) (b : P4) : ℂ := ∑ a ∈ Z, χ (symp a b)

def bit (Z : Finset P4) (b : P4) : ℝ := if b ∈ Z then 1 else 0

def residual (ψ : F2 → ℂ) (Z : Finset P4) : ℝ :=
  ∑ b : P4, ((2 * signed ψ b - bit Z b - (wave Z b).re / 25) ^ 2 +
    ((wave Z b).im / 25) ^ 2)

lemma residual_nonneg (ψ : F2 → ℂ) (Z : Finset P4) : 0 ≤ residual ψ Z :=
  sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma penalty_eq (Z : Finset P4) :
    penalty Z = (Z.card : ℝ) ^ 2 - ∑ b ∈ Z, (wave Z b).re := by
  unfold penalty ker wave
  simp only [Complex.re_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_comm (s := Z) (t := Z), sq]

lemma sum_bit (Z : Finset P4) (f : P4 → ℝ) :
    ∑ b, bit Z b * f b = ∑ b ∈ Z, f b := by
  simp only [bit, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma sum_wave (ψ : F2 → ℂ) (Z : Finset P4) :
    ∑ b, (wave Z b).re * signed ψ b = 25 * ∑ a ∈ Z, signed ψ a := by
  unfold wave
  simp_rw [Complex.re_sum, sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun a _ => signed_dual ψ a

lemma wave_norm (Z : Finset P4) :
    ∑ b, ((wave Z b).re ^ 2 + (wave Z b).im ^ 2) = 625 * (Z.card : ℝ) := by
  have hp (b : P4) : wave Z b * star (wave Z b) =
      ∑ a ∈ Z, ∑ c ∈ Z, χ (symp (a - c) b) := by
    unfold wave
    rw [star_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [star_chi_sg, ← chi_add_sg, symp_sub_left, sub_eq_add_neg]
  have he : (∑ b, wave Z b * star (wave Z b)) = 625 * (Z.card : ℂ) := by
    simp_rw [hp]
    rw [sum_comm]
    have ht (a : P4) (ha : a ∈ Z) : (∑ b, ∑ c ∈ Z, χ (symp (a - c) b)) = 625 := by
      rw [sum_comm]
      simp_rw [total, sub_eq_zero]
      rw [sum_ite_eq, if_pos ha]
    rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, mul_comm]
  have he' : (∑ b, wave Z b * star (wave Z b)) = ((625 * (Z.card : ℝ) : ℝ) : ℂ) := by
    push_cast; exact he
  have hr := congrArg Complex.re he'
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, Complex.ofReal_re, ← sq] at hr
  exact hr

lemma sum_signed (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    {Z : Finset P4} (hz : 0 ∈ Z) :
    ∑ b ∈ Z, signed ψ b = Z.card - 25 * mass ψ Z := by
  have h := sum_erase_eq_sub (f := weylPow ψ) hz
  rw [weylPow_zero_eq_one ψ hn] at h
  unfold signed mass
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_ite_eq',
    if_pos hz, h]
  ring

/-- Exact formula, including the cardinality correction outside the 25-point case. -/
theorem projection (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) :
    25 * residual ψ Z + 2 * penalty Z =
      1562500 * (purity ψ - 49 / 625) + 5000 * mass ψ Z +
        2 * ((Z.card : ℝ) - 25) * ((Z.card : ℝ) - 50) := by
  have pt (b : P4) :
      (2 * signed ψ b - bit Z b - (wave Z b).re / 25) ^ 2 + ((wave Z b).im / 25) ^ 2 =
      4 * signed ψ b ^ 2 + bit Z b * 1 +
      (1/625) * ((wave Z b).re ^ 2 + (wave Z b).im ^ 2) -
      4 * (bit Z b * signed ψ b) - (4/25) * ((wave Z b).re * signed ψ b) +
      (2/25) * (bit Z b * (wave Z b).re) := by
    unfold bit
    split_ifs <;> ring
  unfold residual
  simp_rw [pt]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib]
  simp only [← mul_sum, signed_norm ψ hn, sum_bit, wave_norm, sum_wave,
    sum_signed ψ hn hz, sum_const, nsmul_eq_mul, penalty_eq]
  ring

theorem obstruction (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25) :
    penalty Z ≤ 781250 * (purity ψ - 49 / 625) + 2500 * mass ψ Z := by
  have h := projection ψ hn Z hz
  rw [hc] at h
  norm_num at h
  linarith only [h, residual_nonneg ψ Z]

theorem excludes (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25)
    (test : 2500 * mass ψ Z ≤ penalty Z) : 49 / 625 ≤ purity ψ := by
  linarith only [obstruction ψ hn Z hz hc, test]

lemma ker_nonneg (a b : P4) : 0 ≤ ker a b := by
  have h := Complex.re_le_norm (χ (symp a b))
  rw [norm_chi_sg] at h
  exact sub_nonneg.mpr h

lemma penalty_nonneg (Z : Finset P4) : 0 ≤ penalty Z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ker_nonneg _ _

theorem sparse (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25)
    (h : ∀ a ∈ Z, a ≠ 0 → weylPow ψ a = 0) : 49 / 625 ≤ purity ψ := by
  have ht : mass ψ Z = 0 :=
    sum_eq_zero fun a ha => h a (mem_erase.mp ha).2 (mem_erase.mp ha).1
  apply excludes ψ hn Z hz hc
  rw [ht, mul_zero]
  exact penalty_nonneg Z

end
end QuquintMask

/-!
# A uniform penalty for a noncommuting 25-point set
Liuning Peng (@Magicalliuning) with OpenAI Codex.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMask
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma ker_symm (a b : P4) : ker a b = ker b a := by
  unfold ker
  rw [symp_antisymm a b, ← star_chi_sg, Complex.star_def, Complex.conj_re]

lemma ker_gap (a b : P4) (h : symp a b ≠ 0) : 2 / 3 ≤ ker a b := by
  let u := symp a b
  let z := χ u
  have hu : u ≠ 0 := h
  have hz : z * star z = 1 := by
    unfold z
    rw [star_chi_sg, ← chi_add_sg, add_neg_cancel, chi_zero_sg]
  have hc : 1 + z + z*z + star z*star z + star z = 0 := by
    have ht := sum_chi_zmod5_sg u
    rw [if_neg hu, show (univ : Finset (ZMod 5)) = {0,1,2,3,4} by decide] at ht
    simp only [sum_insert (by decide : (0 : ZMod 5) ∉ ({1,2,3,4} : Finset (ZMod 5))),
      sum_insert (by decide : (1 : ZMod 5) ∉ ({2,3,4} : Finset (ZMod 5))),
      sum_insert (by decide : (2 : ZMod 5) ∉ ({3,4} : Finset (ZMod 5))),
      sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))),
      sum_singleton, mul_zero, mul_one, chi_zero_sg] at ht
    unfold z
    rw [star_chi_sg, ← chi_add_sg, ← chi_add_sg]
    rw [show u * 2 = u+u by ring, show u * 3 = -u + -u by
      rw [show (3 : ZMod 5) = -2 by decide]; ring,
      show u * 4 = -u by rw [show (4 : ZMod 5) = -1 by decide]; ring] at ht
    linear_combination ht
  have hpoly : (z + star z) ^ 2 + (z + star z) - 1 = 0 := by
    linear_combination hc + 2 * hz
  have hr := congrArg Complex.re hpoly
  rw [sq] at hr
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.zero_re, add_neg_cancel,
    mul_zero, sub_zero] at hr
  change (2:ℝ) / 3 ≤ 1 - z.re
  nlinarith only [hr, sq_nonneg (z.re - 1/3)]

lemma symp_smul_right (t : ZMod 5) (a b : P4) : symp a (t • b) = t * symp a b := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma exists_symp_eq_one {a : P4} (ha : a ≠ 0) : ∃ e : P4, symp a e = 1 := by
  by_cases h0 : a.1 0 ≠ 0
  · refine ⟨(0, ![(a.1 0)⁻¹, 0]), ?_⟩
    simp [symp, dot, Fin.sum_univ_two, mul_inv_cancel₀ h0]
  by_cases h1 : a.1 1 ≠ 0
  · refine ⟨(0, ![0, (a.1 1)⁻¹]), ?_⟩
    simp [symp, dot, Fin.sum_univ_two, mul_inv_cancel₀ h1]
  by_cases h2 : a.2 0 ≠ 0
  · refine ⟨(![-(a.2 0)⁻¹, 0], 0), ?_⟩
    simp [symp, dot, Fin.sum_univ_two, mul_inv_cancel₀ h2]
  by_cases h3 : a.2 1 ≠ 0
  · refine ⟨(![0, -(a.2 1)⁻¹], 0), ?_⟩
    simp [symp, dot, Fin.sum_univ_two, mul_inv_cancel₀ h3]
  exfalso
  push Not at h0 h1 h2 h3
  apply ha
  ext i <;> fin_cases i <;> assumption

/-- The common symplectic annihilator of a hyperbolic pair and a nonzero
vector in its orthogonal complement has at most five elements. -/
lemma triple_cap {a b c : P4} (hab : symp a b ≠ 0) (hc : c ≠ 0)
    (hac : symp a c = 0) (hbc : symp b c = 0)
    (U : Finset P4) (hU : ∀ v ∈ U, symp a v = 0 ∧ symp b v = 0 ∧ symp c v = 0) :
    U.card ≤ 5 := by
  obtain ⟨e, he⟩ := exists_symp_eq_one hc
  have hca : symp c a = 0 := by rw [symp_antisymm a c, hac, neg_zero]
  have hcb : symp c b = 0 := by rw [symp_antisymm b c, hbc, neg_zero]
  have hba : symp b a ≠ 0 := by rw [symp_antisymm a b]; exact neg_ne_zero.mpr hab
  let f : (ZMod 5 × ZMod 5 × ZMod 5) × ↥U → P4 :=
    fun p => p.1.1 • a + p.1.2.1 • b + p.1.2.2 • e + p.2.val
  have inj : Function.Injective f := by
    rintro ⟨⟨i,j,k⟩,⟨v,hv⟩⟩ ⟨⟨i',j',k'⟩,⟨v',hv'⟩⟩ h
    change i • a + j • b + k • e + v = i' • a + j' • b + k' • e + v' at h
    obtain ⟨hv1,hv2,hv3⟩ := hU v hv
    obtain ⟨hv1',hv2',hv3'⟩ := hU v' hv'
    have hk := congrArg (symp c) h
    simp only [symp_add_right, symp_smul_right, hca, hcb, he, hv3, hv3',
      mul_zero, mul_one, add_zero, zero_add] at hk
    subst k'
    have hj := congrArg (symp a) h
    simp only [symp_add_right, symp_smul_right, symp_self, hv1, hv1', mul_zero,
      zero_add, add_zero, add_left_inj] at hj
    have hj' := mul_right_cancel₀ hab hj
    subst j'
    have hi := congrArg (symp b) h
    simp only [symp_add_right, symp_smul_right, symp_self, hv2, hv2', mul_zero,
      add_zero, add_left_inj] at hi
    have hi' := mul_right_cancel₀ hba hi
    subst i'
    have heq : v = v' := add_left_cancel h
    subst v'
    rfl
  have h := Fintype.card_le_of_injective f inj
  rw [card_P4] at h
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_coe] at h
  omega

def common (Z : Finset P4) (a b c : P4) : Finset P4 :=
  Z.filter fun v => symp a v = 0 ∧ symp b v = 0 ∧ symp c v = 0

lemma select_third {a b : P4} (hab : symp a b ≠ 0)
    (Z : Finset P4) (hz : 0 ∈ Z) :
    ∃ c ∈ Z, symp a c = 0 ∧ symp b c = 0 ∧ (common Z a b c).card ≤ 5 := by
  by_cases h : ∃ c ∈ Z, symp a c = 0 ∧ symp b c = 0 ∧ c ≠ 0
  · obtain ⟨c, hc, hac, hbc, hc0⟩ := h
    exact ⟨c, hc, hac, hbc, triple_cap hab hc0 hac hbc _ fun _ hv => (mem_filter.mp hv).2⟩
  · refine ⟨0, hz, by simp [symp, dot], by simp [symp, dot], ?_⟩
    have hs : common Z a b 0 ⊆ {0} := by
      intro x hx
      obtain ⟨hx', ha, hb, _⟩ := mem_filter.mp hx
      exact mem_singleton.mpr (by by_contra h0; exact h ⟨x,hx',ha,hb,h0⟩)
    exact le_trans (card_le_card hs) (by simp)

lemma split_penalty (Z S : Finset P4) (hs : S ⊆ Z) :
    penalty Z = penalty S + 2 * (∑ v ∈ Z \ S, ∑ w ∈ S, ker w v) +
      penalty (Z \ S) := by
  let T := Z \ S
  have h (v : P4) : (∑ w ∈ Z, ker v w) =
      (∑ w ∈ T, ker v w) + ∑ w ∈ S, ker v w := (sum_sdiff hs).symm
  have hm : (∑ w ∈ T, ∑ v ∈ S, ker w v) = ∑ w ∈ T, ∑ v ∈ S, ker v w :=
    sum_congr rfl fun w _ => sum_congr rfl fun v _ => ker_symm w v
  have ht : (∑ v ∈ S, ∑ w ∈ T, ker v w) = ∑ w ∈ T, ∑ v ∈ S, ker v w := sum_comm
  unfold penalty
  rw [← sum_sdiff hs (f := fun v => ∑ w ∈ Z, ker v w)]
  change (∑ v ∈ T, ∑ w ∈ Z, ker v w) + _ = _
  simp_rw [h, sum_add_distrib]
  rw [hm, ht]
  unfold T
  ring

theorem incidence_gap (Z : Finset P4) (hz : 0 ∈ Z) (hn : Z.card = 25)
    {a b : P4} (ha : a ∈ Z) (hb : b ∈ Z) (hab : symp a b ≠ 0) :
    76 / 3 ≤ penalty Z := by
  obtain ⟨c,hc,hac,hbc,hcap⟩ := select_third hab Z hz
  have hab' : a ≠ b := by rintro rfl; exact hab (symp_self a)
  have hac' : a ≠ c := by
    rintro rfl
    rw [symp_antisymm a b] at hbc
    exact hab (neg_eq_zero.mp hbc)
  have hbc' : b ≠ c := by rintro rfl; exact hab hac
  let S : Finset P4 := {a,b,c}
  let T := Z \ S
  let D := common Z a b c
  have hs : S ⊆ Z := by
    intro v hv
    simp only [S, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : S.card = 3 := by simp [S,hab',hac',hbc']
  have hT : T.card = 22 := by rw [show T = Z \ S from rfl, card_sdiff_of_subset hs, hn, hcard]
  have hcD : c ∈ D := mem_filter.mpr ⟨hc,hac,hbc,symp_self _⟩
  have hr : T ∩ D ⊆ D.erase c := by
    intro v hv
    obtain ⟨hvT,hvD⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hvT).2 (by simp [S]),hvD⟩
  have hd : (T ∩ D).card ≤ 4 := by
    have he := card_le_card hr
    rw [card_erase_of_mem hcD] at he
    change D.card ≤ 5 at hcap
    omega
  have hmany : 18 ≤ (T \ D).card := by
    have he := card_sdiff_add_card_inter T D
    omega
  have edge (v : P4) (hv : v ∈ T \ D) : 2 / 3 ≤ ∑ w ∈ S, ker w v := by
    have hvZ := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
    have hnot : ¬(symp a v = 0 ∧ symp b v = 0 ∧ symp c v = 0) :=
      fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvZ,h⟩)
    have bound (x : P4) (hx : x ∈ S) (h : symp x v ≠ 0) : 2 / 3 ≤ ∑ w ∈ S, ker w v :=
      (ker_gap x v h).trans (single_le_sum (f := fun w => ker w v) (fun w _ => ker_nonneg w v) hx)
    by_cases h1 : symp a v = 0
    · by_cases h2 : symp b v = 0
      · exact bound c (by simp [S]) (fun h3 => hnot ⟨h1,h2,h3⟩)
      · exact bound b (by simp [S]) h2
    · exact bound a (by simp [S]) h1
  have hsum : 12 ≤ ∑ v ∈ T, ∑ w ∈ S, ker w v := by
    calc
      (12 : ℝ) ≤ ∑ _v ∈ T \ D, (2 / 3 : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
        have he : (18:ℝ) ≤ ((T \ D).card : ℝ) := by exact_mod_cast hmany
        linarith only [he]
      _ ≤ ∑ v ∈ T \ D, ∑ w ∈ S, ker w v := sum_le_sum edge
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun _ _ _ => sum_nonneg fun _ _ => ker_nonneg _ _)
  have hS : 4 / 3 ≤ penalty S := by
    have h2 : ({a,b} : Finset P4) ⊆ S := by simp [S]
    have hinc : penalty {a,b} ≤ penalty S := by
      rw [split_penalty S _ h2]
      have hNN : 0 ≤ ∑ v ∈ S \ {a,b}, ∑ w ∈ ({a,b} : Finset P4), ker w v :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => ker_nonneg _ _
      linarith only [hNN, penalty_nonneg (S \ {a,b})]
    apply le_trans _ hinc
    simp only [penalty, sum_insert (by simp [hab'] : a ∉ ({b} : Finset P4)), sum_singleton]
    linarith only [ker_nonneg a a, ker_nonneg b b, ker_symm a b, ker_gap a b hab]
  rw [split_penalty Z S hs]
  change 76 / 3 ≤ penalty S + 2 * (∑ v ∈ T, ∑ w ∈ S, ker w v) + penalty T
  linarith only [hsum,hS,penalty_nonneg T]

theorem low_mass_commutes (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25)
    (hp : purity ψ ≤ 49 / 625) (hm : mass ψ Z < 19 / 1875) :
    ∀ a ∈ Z, ∀ b ∈ Z, symp a b = 0 := by
  intro a ha b hb
  by_contra h
  linarith only [incidence_gap Z hz hc ha hb h, obstruction ψ hn Z hz hc, hp, hm]

theorem noncommuting_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25)
    {a b : P4} (ha : a ∈ Z) (hb : b ∈ Z) (hab : symp a b ≠ 0) :
    49 / 625 + 2 / 625 * (19 / 1875 - mass ψ Z) ≤ purity ψ := by
  linarith only [incidence_gap Z hz hc ha hb hab, obstruction ψ hn Z hz hc]

end
end QuquintMask

/-!
# Self-polarity and a gap outside a low-mass set
Liuning Peng (@Magicalliuning) with OpenAI Codex.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMask
noncomputable section

def selfPolar (Z : Finset P4) : Prop :=
  ∀ b : P4, b ∈ Z ↔ ∀ a ∈ Z, symp a b = 0

theorem selfPolar_of_commutes (Z : Finset P4)
    (hc : Z.card = 25) (h : ∀ a ∈ Z, ∀ b ∈ Z, symp a b = 0) :
    selfPolar Z := by
  let f : P4 → ℝ := fun b => (wave Z b).re ^ 2 + (wave Z b).im ^ 2
  have hnn (b : P4) : 0 ≤ f b := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu (b : P4) (hb : ∀ a ∈ Z, symp a b = 0) : f b = 625 := by
    have hx : wave Z b = 25 := by
      unfold wave
      rw [sum_congr rfl fun a ha => show χ (symp a b) = 1 by rw [hb a ha, chi_zero_sg]]
      rw [sum_const, hc, nsmul_eq_mul]
      norm_num
    unfold f
    rw [hx]
    norm_num
  have he : (∑ b ∈ Z, f b) = 625 * (Z.card : ℝ) := by
    rw [sum_congr rfl fun b hb => hu b (fun a ha => h a ha b hb),
      sum_const, nsmul_eq_mul, mul_comm]
  have ht : ∑ b, f b = 625 * (Z.card : ℝ) := wave_norm Z
  have h0 : ∑ b ∈ univ \ Z, f b = 0 := by
    have eq := sum_sdiff (subset_univ Z) (f := f)
    linarith only [eq, he, ht]
  intro b
  refine ⟨fun hb a ha => h a ha b hb, fun hb => ?_⟩
  by_contra hnot
  have hle := single_le_sum (f := f) (s := univ \ Z) (fun v _ => hnn v)
    (mem_sdiff.mpr ⟨mem_univ b,hnot⟩)
  rw [hu b hb, h0] at hle
  norm_num at hle

theorem selfPolar.closed {Z : Finset P4} (h : selfPolar Z) :
    (0 : P4) ∈ Z ∧ (∀ a ∈ Z, ∀ b ∈ Z, a + b ∈ Z) ∧
    (∀ t : ZMod 5, ∀ a ∈ Z, t • a ∈ Z) := by
  refine ⟨(h 0).mpr (fun x _ => by simp [symp,dot]), ?_, ?_⟩
  · intro a ha b hb
    refine (h (a+b)).mpr fun x hx => ?_
    rw [symp_add_right, (h a).mp ha x hx, (h b).mp hb x hx, add_zero]
  · intro t a ha
    refine (h (t • a)).mpr fun x hx => ?_
    rw [symp_smul_right, (h a).mp ha x hx, mul_zero]

theorem distance (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25) :
    ∑ a, (signed ψ a - bit Z a) ^ 2 =
      15625 * (purity ψ - 49 / 625) + 50 * mass ψ Z := by
  have he (a : P4) : (signed ψ a - bit Z a) ^ 2 =
      signed ψ a ^ 2 - 2 * (bit Z a * signed ψ a) + bit Z a * 1 := by
    unfold bit; split_ifs <;> ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, signed_norm ψ hn, sum_bit, sum_bit,
    sum_signed ψ hn hz, sum_const, nsmul_eq_mul, hc]
  push_cast
  ring

theorem outside (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25) (hp : purity ψ ≤ 49 / 625)
    (hm : mass ψ Z ≤ 19 / 1875) {a : P4} (ha : a ∉ Z) :
    1 / 90 < weylPow ψ a ∧ weylPow ψ a < 31 / 450 := by
  have h0 : a ≠ 0 := by rintro rfl; exact ha hz
  have hl := single_le_sum (f := fun b => (signed ψ b - bit Z b) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ a)
  rw [distance ψ hn Z hz hc, bit, if_neg ha, signed, if_neg h0] at hl
  constructor <;> nlinarith only [hp, hm, hl]

theorem low_mass_structure (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25) (hp : purity ψ ≤ 49 / 625)
    (hm : mass ψ Z < 19 / 1875) :
    selfPolar Z ∧ ∀ a : P4, a ∈ Z ↔ (a = 0 ∨ weylPow ψ a < 1 / 90) := by
  refine ⟨selfPolar_of_commutes Z hc (low_mass_commutes ψ hn Z hz hc hp hm), ?_⟩
  intro a
  constructor
  · intro ha
    by_cases h0 : a = 0
    · exact Or.inl h0
    have hnneg (b : P4) : 0 ≤ weylPow ψ b := sq_nonneg _
    have hle : weylPow ψ a ≤ mass ψ Z :=
      single_le_sum (f := weylPow ψ) (fun b _ => hnneg b) (mem_erase.mpr ⟨h0,ha⟩)
    right; linarith only [hle,hm]
  · rintro (rfl|h)
    · exact hz
    by_contra ha
    exact (outside ψ hn Z hz hc hp hm.le ha).1.not_ge h.le

theorem exact_sparse (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (Z : Finset P4) (hz : 0 ∈ Z) (hc : Z.card = 25)
    (hp : purity ψ ≤ 49 / 625) (hm : mass ψ Z = 0) :
    purity ψ = 49 / 625 ∧ selfPolar Z ∧
      ∀ a : P4, weylPow ψ a = if a = 0 then 1 else if a ∈ Z then 0 else 1 / 25 := by
  have he : purity ψ = 49 / 625 :=
    le_antisymm hp (excludes ψ hn Z hz hc (by rw [hm, mul_zero]; exact penalty_nonneg Z))
  have hpolar := (low_mass_structure ψ hn Z hz hc hp (by rw [hm]; norm_num)).1
  refine ⟨he, hpolar, ?_⟩
  intro a
  have hl := single_le_sum (f := fun b => (signed ψ b - bit Z b) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ a)
  rw [distance ψ hn Z hz hc, he, hm] at hl
  have ht : signed ψ a = bit Z a := by nlinarith only [hl]
  by_cases h0 : a = 0
  · rw [if_pos h0, h0, weylPow_zero_eq_one ψ hn]
  rw [if_neg h0]
  rw [signed, if_neg h0, bit] at ht
  split_ifs at ht ⊢ <;> linarith only [ht]

end
end QuquintMask

/-!
# Exact reconstruction and variational certificates from exterior Weyl powers
Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMask
noncomputable section

/-- Invertibility on every set smaller than the diagonal coefficient.
The entries have no positivity or symmetry requirement. -/
def block {ι : Type*} [Fintype ι] (d : ℝ) (K : ι → ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := d * f i - ∑ j, K i j * f j
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_sub, mul_sum]
    have he (j : ι) : K i j * (c * f j) = c * (K i j * f j) := by ring
    simp_rw [he]
    ring

theorem block_bijective {ι : Type*} [Fintype ι] {d : ℝ} {K : ι → ι → ℝ}
    (hd : (Fintype.card ι : ℝ) < d) (hK : ∀ i j, |K i j| ≤ 1) :
    Function.Bijective (block d K) := by
  suffices h : Function.Injective (block d K) from ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext x
  obtain ⟨i,_,hi⟩ := (univ : Finset ι).exists_max_image (fun j => |f j|)
    ⟨x, mem_univ x⟩
  have hh := congrFun hf i
  change d * f i - (∑ j, K i j * f j) = 0 at hh
  have eq := sub_eq_zero.mp hh
  have hd0 : 0 ≤ d := le_trans (Nat.cast_nonneg _) hd.le
  have hle : d * |f i| ≤ Fintype.card ι * |f i| := by
    calc
      _ = |∑ j, K i j * f j| := by rw [← eq, abs_mul, abs_of_nonneg hd0]
      _ ≤ ∑ j, |K i j * f j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, |f i| := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hK i j)).trans (hi j hj)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hi0 : |f i| ≤ 0 := le_of_not_gt fun h => (mul_lt_mul_of_pos_right hd h).not_ge hle
  exact abs_nonpos_iff.mp ((hi x (mem_univ x)).trans hi0)

def cosine (a b : P4) : ℝ := (χ (symp a b)).re

lemma cosine_symm (a b : P4) : cosine a b = cosine b a := by
  unfold cosine
  rw [symp_antisymm a b, ← star_chi_sg, Complex.star_def, Complex.conj_re]

lemma cosine_bound (a b : P4) : |cosine a b| ≤ 1 := by
  simpa only [cosine, norm_chi_sg] using Complex.abs_re_le_norm (χ (symp a b))

lemma real_dual (ψ : F2 → ℂ) (a : P4) :
    ∑ b, cosine a b * weylPow ψ b = 25 * weylPow ψ a := by
  have hr := congrArg Complex.re (symp_fourier_weylPow ψ a)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.im_ofNat, mul_zero, sub_zero, Complex.re_ofNat] at hr
  exact hr

def exterior (A : Finset P4) (r : P4 → ℝ) (a : ↥A) : ℝ :=
  ∑ b ∈ univ \ A, cosine a.val b * r b

def transfer (A : Finset P4) : (↥A → ℝ) →ₗ[ℝ] (↥A → ℝ) :=
  block 25 (fun i j => cosine i.val j.val)

lemma transfer_bijective (A : Finset P4) (ha : A.card ≤ 24) :
    Function.Bijective (transfer A) := by
  have hd : (Fintype.card (↥A) : ℝ) < 25 := by
    rw [Fintype.card_coe]
    exact_mod_cast (show A.card < 25 by omega)
  unfold transfer
  exact block_bijective (ι := ↥A) (d := 25)
    (K := fun i j : ↥A => cosine i.val j.val) hd
    (fun i j => cosine_bound i.val j.val)

lemma transfer_eq (ψ : F2 → ℂ) (A : Finset P4) :
    transfer A (fun a => weylPow ψ a.val) = exterior A (weylPow ψ) := by
  funext a
  change 25 * weylPow ψ a.val - (∑ b : ↥A, cosine a.val b.val * weylPow ψ b.val) = _
  have h := sum_sdiff (subset_univ A) (f := fun b => cosine a.val b * weylPow ψ b)
  rw [real_dual] at h
  rw [Finset.sum_coe_sort A (fun b => cosine a.val b * weylPow ψ b)]
  unfold exterior
  linarith only [h]

theorem recover (A : Finset P4) (hA : A.card ≤ 24) (ψ φ : F2 → ℂ)
    (h : ∀ b ∉ A, weylPow ψ b = weylPow φ b) :
    weylPow ψ = weylPow φ := by
  have he : exterior A (weylPow ψ) = exterior A (weylPow φ) := by
    funext a
    exact sum_congr rfl fun b hb => by rw [h b (mem_sdiff.mp hb).2]
  have hi : (fun a : ↥A => weylPow ψ a.val) = fun a => weylPow φ a.val := by
    apply (transfer_bijective A hA).1
    rw [transfer_eq, transfer_eq, he]
  funext a
  by_cases ha : a ∈ A
  · exact congrFun hi ⟨a,ha⟩
  · exact h a ha

lemma transfer_symmetric (A : Finset P4) (u v : ↥A → ℝ) :
    ∑ i, u i * transfer A v i = ∑ i, transfer A u i * v i := by
  change (∑ i : ↥A, u i * (25 * v i - ∑ j : ↥A, cosine i.val j.val * v j)) =
    ∑ i : ↥A, (25 * u i - ∑ j : ↥A, cosine i.val j.val * u j) * v i
  simp only [mul_sub, sub_mul, mul_sum, sum_mul, sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [cosine_symm j.val i.val]; ring

/-- A lower bound determined entirely by the exterior and the real test vector u. -/
def score (A : Finset P4) (r : P4 → ℝ) (u : ↥A → ℝ) : ℝ :=
  (∑ b ∈ univ \ A, r b ^ 2) +
    2 * (∑ a, u a * exterior A r a) - ∑ a, transfer A u a ^ 2

theorem score_identity (ψ : F2 → ℂ) (A : Finset P4) (u : ↥A → ℝ) :
    25 * purity ψ = score A (weylPow ψ) u +
      ∑ a : ↥A, (weylPow ψ a.val - transfer A u a) ^ 2 := by
  have ht := sum_sdiff (subset_univ A) (f := fun a => weylPow ψ a ^ 2)
  rw [← Finset.sum_coe_sort A (fun a => weylPow ψ a ^ 2), ← purity_eq_weylPow] at ht
  have hx (a : ↥A) : (weylPow ψ a.val - transfer A u a) ^ 2 =
      weylPow ψ a.val ^ 2 - 2 * (transfer A u a * weylPow ψ a.val) + transfer A u a ^ 2 := by ring
  unfold score
  rw [← transfer_eq, transfer_symmetric]
  simp_rw [hx]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [ht]

/-- Exact certificate. The 24 missing entries need not form a subgroup. -/
theorem exterior_iff (ψ : F2 → ℂ) (A : Finset P4) (hA : A.card ≤ 24) :
    49 / 625 ≤ purity ψ ↔ ∃ u, 49 / 25 ≤ score A (weylPow ψ) u := by
  constructor
  · intro hp
    obtain ⟨u,hu⟩ := (transfer_bijective A hA).2 (fun a => weylPow ψ a.val)
    refine ⟨u, ?_⟩
    have h := score_identity ψ A u
    simp only [hu, sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero] at h
    linarith only [hp,h]
  · rintro ⟨u,hu⟩
    have nn : 0 ≤ ∑ a : ↥A, (weylPow ψ a.val - transfer A u a) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hu, nn, score_identity ψ A u]

theorem h2_iff (A : Finset P4) (hA : A.card ≤ 24) :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R2.H2 ↔
      ∀ ψ, IsNormalized ψ → ∃ u, 49 / 25 ≤ score A (weylPow ψ) u := by
  have ht : (∀ ψ, IsNormalized ψ → 49 / 625 ≤ purity ψ) ↔
      ∀ ψ, IsNormalized ψ → ∃ u, 49 / 25 ≤ score A (weylPow ψ) u := by
    exact forall_congr' fun ψ => imp_congr_right fun _ => exterior_iff ψ A hA
  rw [← ht, QuquintGlobal.exact, QuquintBridge.exactWindow]

end
end QuquintMask

#print axioms QuquintMask.symp_fourier_weylPow
#print axioms QuquintMask.signed_dual
#print axioms QuquintMask.signed_norm
#print axioms QuquintMask.projection
#print axioms QuquintMask.obstruction
#print axioms QuquintMask.excludes
#print axioms QuquintMask.sparse
#print axioms QuquintMask.ker_gap
#print axioms QuquintMask.triple_cap
#print axioms QuquintMask.incidence_gap
#print axioms QuquintMask.low_mass_commutes
#print axioms QuquintMask.noncommuting_lower
#print axioms QuquintMask.low_mass_structure
#print axioms QuquintMask.exact_sparse
#print axioms QuquintMask.selfPolar.closed
#print axioms QuquintMask.outside
#print axioms QuquintMask.recover
#print axioms QuquintMask.block_bijective
#print axioms QuquintMask.score_identity
#print axioms QuquintMask.exterior_iff
#print axioms QuquintMask.h2_iff
