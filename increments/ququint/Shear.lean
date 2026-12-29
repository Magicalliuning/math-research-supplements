import Reduction

/-!
Credit: Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The character and Parseval proofs are adapted from @longvvy's R2.H1,
https://github.com/lefttosolve2/open-math-agents/pull/388642 (Apache-2.0).
-/
namespace QuquintShear
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1
private noncomputable def χ (a : ZMod 5) : ℂ := ω ^ a.val

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_ne_one {a : ZMod 5} (ha : a ≠ 0) : χ a ≠ 1 := by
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
    apply Complex.ofReal_injective
    push_cast
    exact heq
  have hmul : (a.val : ℤ) = 5 * k := by
    have : (a.val : ℝ) = (5 * k : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hlt : a.val < 5 := a.val_lt
  have hpos : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h0 | hp
    · exfalso
      apply ha
      have hcast : (a.val : ZMod 5) = 0 := by simp [h0]
      simpa [ZMod.natCast_zmod_val] using hcast
    · exact hp
  omega

private lemma chi_add (a b : ZMod 5) : χ (a + b) = χ a * χ b := by
  unfold χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma chi_zero : χ 0 = 1 := by
  simp [χ]

private lemma norm_chi (a : ZMod 5) : ‖χ a‖ = 1 := by
  simp [χ, norm_omega]

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

private lemma star_chi (a : ZMod 5) : star (χ a) = χ (-a) := by
  have h1 : χ a * star (χ a) = 1 := by
    rw [mul_star_eq_norm_sq, norm_chi]
    simp
  have h2 : χ a * χ (-a) = 1 := by
    rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : χ a ≠ 0 := by
    intro h0
    have := norm_chi a
    simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_chi_zmod (a : ZMod 5) :
    (∑ t : ZMod 5, χ (a * t)) = if a = 0 then 5 else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [chi_zero]
  · rw [if_neg ha]
    have hshift : χ a * (∑ t : ZMod 5, χ (a * t)) = ∑ t : ZMod 5, χ (a * t) := by
      rw [Finset.mul_sum]
      calc
        ∑ t : ZMod 5, χ a * χ (a * t)
            = ∑ t : ZMod 5, χ (a * (t + 1)) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← chi_add]
              congr 1
              ring
        _ = ∑ t : ZMod 5, χ (a * t) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ (fun _ => rfl)
    have hmul : (χ a - 1) * (∑ t : ZMod 5, χ (a * t)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (chi_ne_one ha))

private lemma dot_add_right (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma sum_chi_dot (z : F2) :
    (∑ v : F2, χ (dot v z)) = if z = 0 then 25 else 0 := by
  have hsplit : (∑ v : F2, χ (dot v z)) =
      (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
    let e : F2 ≃ ZMod 5 × ZMod 5 :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun v => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    calc
      ∑ v : F2, χ (dot v z)
          = ∑ p : ZMod 5 × ZMod 5, χ (z 0 * p.1) * χ (z 1 * p.2) := by
            refine Fintype.sum_equiv e _ _ fun v => ?_
            simp only [e, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, chi_add]
            congr 1 <;> ring_nf
      _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, χ (z 0 * v0) * χ (z 1 * v1) :=
            Fintype.sum_prod_type _
      _ = (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v0 _ => ?_
            rw [Finset.mul_sum]
  rw [hsplit, sum_chi_zmod, sum_chi_zmod]
  by_cases hz : z = 0
  · subst hz
    norm_num
  · rw [if_neg hz]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma parseval_F2 (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2) = 25 * ∑ w : F2, ‖g w‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hnorm_sq]
  calc
    ∑ v : F2, (∑ w : F2, g w * χ (dot v w)) * star (∑ w : F2, g w * χ (dot v w))
        = ∑ v : F2, ∑ w₁ : F2, ∑ w₂ : F2,
            g w₁ * star (g w₂) * χ (dot v (w₁ - w₂)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]
          ring
    _ = ∑ w₁ : F2, ∑ w₂ : F2, g w₁ * star (g w₂) * (∑ v : F2, χ (dot v (w₁ - w₂))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ w₁ : F2, ∑ w₂ : F2, if w₁ = w₂ then (25 : ℂ) * (g w₁ * star (g w₂)) else 0 := by
          refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
          rw [sum_chi_dot]
          by_cases h : w₁ = w₂
          · subst h
            simp [mul_comm]
          · have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr h
            simp [h, hsub]
    _ = 25 * ∑ w : F2, g w * star (g w) := by
          simp [Finset.mul_sum]


private noncomputable def FT (g : F2 → ℂ) (k : F2) : ℂ :=
  ∑ x, g x * χ (dot k x)

private lemma innerFT (f g : F2 → ℂ) :
    (∑ k, star (FT f k) * FT g k) = 25 * ∑ x, star (f x) * g x := by
  calc
    _ = ∑ k, ∑ x, ∑ y, star (f x) * g y * χ (dot k (y - x)) := by
      refine sum_congr rfl fun k _ => ?_
      unfold FT
      rw [star_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [dot_sub_right, sub_eq_add_neg, chi_add, star_mul, star_chi]
      ring
    _ = ∑ x, ∑ y, star (f x) * g y * ∑ k, χ (dot k (y-x)) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
    _ = _ := by
      simp_rw [sum_chi_dot, sub_eq_zero]
      simp [mul_ite, mul_sum, mul_comm]

private lemma dot_sym (x y : F2) : dot x y = dot y x := by
  simp [dot,mul_comm]

private lemma fourier_action (g : F2 → ℂ) (u v : F2) :
    (∑ k : F2, star (FT g (k+u) / 5) * χ (dot v k) * (FT g k / 5)) =
      χ (-dot u v) * ∑ x, star (g (x+v)) * χ (-dot u x) * g x := by
  let f := fun x => g x * χ (dot u x)
  let h := fun x => g (x-v)
  have ef (k) : FT f k = FT g (k+u) := by
    refine sum_congr rfl fun x _ => ?_
    rw [dot_sym (k+u), dot_add_right, dot_sym x k, dot_sym x u, chi_add]
    unfold f
    ring
  have eh (k) : FT h k = χ (dot v k) * FT g k := by
    unfold FT
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight v) _ _ fun x => ?_
    simp only [h, Equiv.subRight_apply]
    rw [dot_sym v k]
    have ex : χ (dot k x) = χ (dot k v) * χ (dot k (x-v)) := by
      rw [← chi_add, ← dot_add_right, add_sub_cancel]
    rw [ex]
    ring
  calc
    _ = (∑ k, star (FT f k) * FT h k) / 25 := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [ef,eh,star_div₀]
      simp only [star_ofNat]
      ring
    _ = ∑ x, star (f x) * h x := by rw [innerFT]; ring
    _ = _ := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight v) _ _ fun x => ?_
      simp only [f, h, Equiv.subRight_apply, sub_add_cancel, star_mul, star_chi]
      have ex : χ (-dot u x) = χ (-dot u v) * χ (-dot u (x-v)) := by
        rw [← chi_add, ← neg_add, ← dot_add_right, add_sub_cancel]
      rw [ex]
      ring

private lemma polar (Q : F2 → F2) (hs : ∀ x y, dot (Q x) y = dot (Q y) x)
    (x u v : F2) :
    -(2 * dot (Q (x+v)) (x+v)) + (-dot u x) + 2 * dot (Q x) x =
    -(2 * dot (Q v) v) + dot (Q v - u) x := by
  rw [dot_add_right, hs (x+v) x, hs (x+v) v, dot_add_right, dot_add_right,
    hs x v, dot_sym (Q v - u), dot_sub_right, dot_sym x (Q v), dot_sym x u]
  have five : (5 : ZMod 5) = 0 := by decide
  linear_combination -dot (Q v) x * five

theorem shear : H2 := by
  intro ψ hn Q _ hs
  let g := fun x => ψ x * χ (2 * dot (Q x) x)
  let φ := fun k => FT g k / 5
  have gn : ∑ x, ‖g x‖^2 = 1 := by
    simpa only [g, norm_mul, norm_chi, mul_one] using (show ∑ x, ‖ψ x‖^2 = 1 from hn)
  refine ⟨φ, ?_, ?_⟩
  · have hf : (∑ k, ‖FT g k‖ ^ 2) = 25 * ∑ x, ‖g x‖^2 := parseval_F2 g
    unfold IsNormalized φ
    simp only [norm_div, Complex.norm_ofNat, div_pow, ← sum_div, hf, gn]
    norm_num
  · intro u v
    have he : (∑ x, star (g (x + v)) * χ (-dot u x) * g x) =
        χ (-(2 * dot (Q v) v)) *
          ∑ x, star (ψ (x + v)) * χ (dot (Q v - u) x) * ψ x := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have h := congrArg χ (polar Q hs x u v)
      simp only [chi_add] at h
      unfold g
      rw [star_mul, star_chi]
      linear_combination (star (ψ (x+v)) * ψ x) * h
    change (‖∑ k, star (FT g (k+u) / 5) * χ (dot v k) * (FT g k / 5)‖ ^ 2 - 1/26)^2 =
      (‖∑ x, star (ψ (x+v)) * χ (dot (Q v - u) x) * ψ x‖ ^ 2 - 1/26)^2
    rw [fourier_action, he, norm_mul, norm_mul, norm_chi, norm_chi, one_mul, one_mul]

end QuquintShear
