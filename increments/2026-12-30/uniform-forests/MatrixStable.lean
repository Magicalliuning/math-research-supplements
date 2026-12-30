import ThreeTermMain

/-!
# Matrix Real Stability of the Rooted-Forest Partition Polynomial (`IK` / `hokma`)

Proves the full symmetric-matrix half-plane stability theorem for
```
  forestMatPoly E M = ∑_{F ⊆ E, acyclic} w^F · det(I_{comp(F)} + C_F M C_Fᵀ)
```
by a completely elementary edge-insertion induction (zero multivariate `MPoly`
derivatives, zero Borcea-Brändén machinery):
- Base case `E = []`: `det(I + M) ≠ 0` when `Im(x* M x) > 0` for all `x ≠ 0`.
- Inductive step `(i, j, t) :: E`: transvection identity gives
  `forestMatPoly ((i, j, t) :: E) M = a - t · c`, where
  `g(z) = forestMatPoly E (N + z · (e_i e_iᵀ + e_j e_jᵀ)) = a + b z + c z²`
  has no zeros in `{Im z ≥ 0}`; two roots in `{Im z < 0}` can never multiply
  to a positive real `t > 0`.

As immediate corollaries:
1. `rayleigh_forestMatPoly`: for any symmetric real `M` with `I_c + C_F M C_Fᵀ ≻ 0`
   (e.g. diagonal `m ≥ 0`) and any `u, r : V → ℝ`, the coefficients of
   `forestMatPoly E (M + s u uᵀ + t r rᵀ) = a + b s + c t + d s t` satisfy `b c ≥ a d`.
2. `lem_energy_attachment`: Lemma `lem:energy` of `hokma/Submission.tex`:
   for any `cleanW` nonnegative graph `E_J` on `J`, `m ≥ 0`, `j ∈ J`, and `r : J → ℝ`,
   with `K = -∂_{m_j} N`, we have `rᵀ K r ≥ 0` and Cauchy–Schwarz yields
   `rᵀ K r ≥ ((N r)_j)²`!

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph Matrix BigOperators

section MatrixHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Imaginary-positive-definite condition on a complex matrix `M`. -/
def ImPosDef {V : Type*} [Fintype V] (M : Matrix V V ℂ) : Prop :=
  ∀ x : V → ℂ, x ≠ 0 → 0 < (∑ u : V, ∑ v : V, star (x u) * M u v * x v).im

/-- `M` is Hermitian-symmetric / complex-symmetric with real imaginary part (`M.IsSymm` suffices). -/
lemma det_ne_zero_of_imPosDef {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} (hM : ImPosDef M) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨x, hxne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hzero : (∑ u : V, ∑ v : V, star (x u) * M u v * x v) = 0 := by
    have : ∀ u : V, ∑ v : V, star (x u) * M u v * x v = star (x u) * (M.mulVec x u) := by
      intro u; rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp_rw [this, hx0]; simp
  exact (hM x hxne).ne' (by rw [hzero]; simp)

lemma im_quad_add {V : Type*} [Fintype V] (A B : Matrix V V ℂ) (x : V → ℂ) :
    (∑ u : V, ∑ v : V, star (x u) * (A + B) u v * x v).im =
    (∑ u : V, ∑ v : V, star (x u) * A u v * x v).im +
    (∑ u : V, ∑ v : V, star (x u) * B u v * x v).im := by
  have h : (∑ u : V, ∑ v : V, star (x u) * (A + B) u v * x v) =
      (∑ u : V, ∑ v : V, star (x u) * A u v * x v) +
      (∑ u : V, ∑ v : V, star (x u) * B u v * x v) := by
    simp_rw [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [h, Complex.add_im]

lemma im_quad_one {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℂ) :
    (∑ u : V, ∑ v : V, star (x u) * (1 : Matrix V V ℂ) u v * x v).im = 0 := by
  have h : (∑ u : V, ∑ v : V, star (x u) * (1 : Matrix V V ℂ) u v * x v) =
      ∑ u : V, (Complex.normSq (x u) : ℂ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change (starRingEnd ℂ) (x u) * x u = _
    rw [mul_comm, Complex.mul_conj]
  rw [h, Complex.im_sum]; simp

lemma im_quad_smul_real_rank1 {V : Type*} [Fintype V] (t : ℝ) (d : V → ℝ) (x : V → ℂ) :
    (∑ u : V, ∑ v : V, star (x u) * ((t : ℂ) • Matrix.vecMulVec (fun i => (d i : ℂ)) (fun i => (d i : ℂ))) u v * x v).im = 0 := by
  set s : ℂ := ∑ v : V, (d v : ℂ) * x v
  have h : (∑ u : V, ∑ v : V, star (x u) * ((t : ℂ) • Matrix.vecMulVec (fun i => (d i : ℂ)) (fun i => (d i : ℂ))) u v * x v) =
      (t : ℂ) * (Complex.normSq s : ℂ) := by
    have hstar : ∑ u : V, star (x u) * (d u : ℂ) = star s := by
      change ∑ u : V, (starRingEnd ℂ) (x u) * (d u : ℂ) = (starRingEnd ℂ) (∑ v : V, (d v : ℂ) * x v)
      rw [map_sum]; refine Finset.sum_congr rfl fun u _ => ?_; simp [mul_comm]
    calc ∑ u : V, ∑ v : V, star (x u) * ((t : ℂ) * ((d u : ℂ) * (d v : ℂ))) * x v
        = (t : ℂ) * ((∑ u : V, star (x u) * (d u : ℂ)) * (∑ v : V, (d v : ℂ) * x v)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = (t : ℂ) * (star s * s) := by rw [hstar]
      _ = (t : ℂ) * (Complex.normSq s : ℂ) := by
            congr 1; change (starRingEnd ℂ) s * s = _; rw [mul_comm, Complex.mul_conj]
  rw [h]; simp [Complex.mul_im]

lemma im_quad_smul_diag_rank1 {V : Type*} [Fintype V] (z : ℂ) (d : V → ℝ) (x : V → ℂ) :
    (∑ u : V, ∑ v : V, star (x u) * (z • Matrix.vecMulVec (fun i => (d i : ℂ)) (fun i => (d i : ℂ))) u v * x v).im =
      z.im * Complex.normSq (∑ v : V, (d v : ℂ) * x v) := by
  set s : ℂ := ∑ v : V, (d v : ℂ) * x v
  have h : (∑ u : V, ∑ v : V, star (x u) * (z • Matrix.vecMulVec (fun i => (d i : ℂ)) (fun i => (d i : ℂ))) u v * x v) =
      z * (Complex.normSq s : ℂ) := by
    have hstar : ∑ u : V, star (x u) * (d u : ℂ) = star s := by
      change ∑ u : V, (starRingEnd ℂ) (x u) * (d u : ℂ) = (starRingEnd ℂ) (∑ v : V, (d v : ℂ) * x v)
      rw [map_sum]; refine Finset.sum_congr rfl fun u _ => ?_; simp [mul_comm]
    calc ∑ u : V, ∑ v : V, star (x u) * (z * ((d u : ℂ) * (d v : ℂ))) * x v
        = z * ((∑ u : V, star (x u) * (d u : ℂ)) * (∑ v : V, (d v : ℂ) * x v)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = z * (star s * s) := by rw [hstar]
      _ = z * (Complex.normSq s : ℂ) := by
            congr 1; change (starRingEnd ℂ) s * s = _; rw [mul_comm, Complex.mul_conj]
  rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Adding `t • single q q 1` increases `det` by `t` times the principal minor deleting `q`. -/
lemma det_add_single_diag (B : Matrix α α ℂ) (q : α) (t : ℂ) :
    (B + t • Matrix.single q q (1 : ℂ)).det =
      B.det + t * (B.submatrix (Subtype.val : {x : α // x ≠ q} → α) Subtype.val).det := by
  have hrow (i : α) : (B + t • Matrix.single q q (1 : ℂ)) i =
      if i = q then B q + t • Pi.single q (1 : ℂ) else B i := by
    ext j; by_cases hi : i = q
    · subst hi; by_cases hj : j = i
      · subst hj; simp [Pi.single_eq_same]
      · simp [Ne.symm hj, hj]
    · simp [hi, Ne.symm hi]
  have hlin := Matrix.det_updateRow_add (B + t • Matrix.single q q (1 : ℂ)) q (B q) (t • Pi.single q (1 : ℂ))
  have hsm := Matrix.det_updateRow_smul (B + t • Matrix.single q q (1 : ℂ)) q t (Pi.single q (1 : ℂ))
  have hupd_eq : (B + t • Matrix.single q q (1 : ℂ)).updateRow q (B q + t • Pi.single q (1 : ℂ)) =
      B + t • Matrix.single q q (1 : ℂ) := by
    ext i j; by_cases hi : i = q
    · subst hi; simp [Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [Matrix.updateRow_ne hi]
  have hupd_B : (B + t • Matrix.single q q (1 : ℂ)).updateRow q (B q) = B := by
    ext i j; by_cases hi : i = q
    · subst hi; simp [Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne hi, Ne.symm hi]
  have hupd_e : (B + t • Matrix.single q q (1 : ℂ)).updateRow q (Pi.single q (1 : ℂ)) =
      B.updateRow q (Pi.single q (1 : ℂ)) := by
    ext i j; by_cases hi : i = q
    · subst hi; simp [Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne hi, Ne.symm hi]
  rw [← hupd_eq, hlin, hupd_B, hsm, hupd_e]
  congr 1; congr 1
  -- Expand `det (B.updateRow q (Pi.single q 1))` along row `q` via Leibniz formula.
  let M := B.updateRow q (Pi.single q (1 : ℂ))
  rw [Matrix.det_apply, Matrix.det_apply]
  have hzero (σ : Equiv.Perm α) (hσ : σ q ≠ q) :
      Equiv.Perm.sign σ • ∏ i : α, M (σ i) i = 0 := by
    have hne : σ.symm q ≠ q := fun he => hσ (by
      calc σ q = σ (σ.symm q) := congrArg σ he.symm
        _ = q := Equiv.apply_symm_apply σ q)
    have h0 : M (σ (σ.symm q)) (σ.symm q) = 0 := by
      rw [Equiv.apply_symm_apply]; simp [M, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    have hp : ∏ i : α, M (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm q)) h0
    simp [hp]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm α => σ q = q)]
  have hrem : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => ¬ σ q = q),
      Equiv.Perm.sign σ • ∏ i : α, M (σ i) i = 0 :=
    Finset.sum_eq_zero fun σ hσ => hzero σ (Finset.mem_filter.mp hσ).2
  rw [hrem, add_zero]
  let peFun (τ : Equiv.Perm {x : α // x ≠ q}) : Equiv.Perm α :=
    { toFun := fun x => if h : x = q then q else (τ ⟨x, h⟩).val
      invFun := fun x => if h : x = q then q else (τ.symm ⟨x, h⟩).val
      left_inv := fun x => by
        by_cases h : x = q
        · simp [h]
        · simp [h, (τ ⟨x, h⟩).2]
      right_inv := fun x => by
        by_cases h : x = q
        · simp [h]
        · simp [h, (τ.symm ⟨x, h⟩).2] }
  let pe : Equiv.Perm {x : α // x ≠ q} ≃ {σ : Equiv.Perm α // σ q = q} :=
    { toFun := fun τ => ⟨peFun τ, by simp [peFun]⟩
      invFun := fun ⟨σ, hσ⟩ =>
        { toFun := fun x => ⟨σ x.val, fun h => x.2 (σ.injective (h.trans hσ.symm))⟩
          invFun := fun x => ⟨σ.symm x.val, fun h => x.2 (by
            calc x.val = σ (σ.symm x.val) := (σ.apply_symm_apply x.val).symm
              _ = σ q := congrArg σ h
              _ = q := hσ)⟩
          left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
          right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val) }
      left_inv := fun τ => by ext x; simp [peFun, x.2]
      right_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; ext x; by_cases h : x = q
        · simp [peFun, h, hσ]
        · simp [peFun, h] }
  rw [show (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α => σ q = q),
        Equiv.Perm.sign σ • ∏ i : α, M (σ i) i) =
      ∑ τ : Equiv.Perm {x : α // x ≠ q},
        Equiv.Perm.sign (pe τ).val • ∏ i : α, M ((pe τ).val i) i from
    (Finset.sum_bij (fun τ _ => (pe τ).val)
      (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pe τ).2⟩)
      (fun τ₁ _ τ₂ _ h => pe.injective (Subtype.ext h))
      (fun σ hσ => ⟨pe.symm ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _,
        congrArg Subtype.val (pe.apply_symm_apply ⟨σ, (Finset.mem_filter.mp hσ).2⟩)⟩)
      (fun _ _ => rfl)).symm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsign : Equiv.Perm.sign (pe τ).val = Equiv.Perm.sign τ := by
    have hext : (pe τ).val = τ.extendDomain (Equiv.refl {x : α // x ≠ q}) := by
      ext x; by_cases h : x = q
      · simp [pe, peFun, h, Equiv.Perm.extendDomain_apply_not_subtype]
      · simp [pe, peFun, h, Equiv.Perm.extendDomain_apply_subtype]
    rw [hext, Equiv.Perm.sign_extendDomain]
  rw [hsign]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  have hq : M ((pe τ).val q) q = 1 := by simp [pe, peFun, M, Matrix.updateRow_self]
  rw [hq, one_mul]
  exact Finset.prod_bij (fun x hx => ⟨x, Finset.ne_of_mem_erase hx⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y _ => ⟨y.val, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
    (fun x hx => by
      have hne : x ≠ q := Finset.ne_of_mem_erase hx
      have h1 : (pe τ).val x = (τ ⟨x, hne⟩).val := by simp [pe, peFun, hne]
      rw [h1]; simp [M, Matrix.updateRow_ne (τ ⟨x, hne⟩).2])

/-- Two distinct real-negative-imaginary roots cannot multiply to a positive real `t > 0`. -/
lemma no_pos_real_prod_of_im_neg {r₁ r₂ : ℂ} (h1 : r₁.im < 0) (h2 : r₂.im < 0)
    {t : ℝ} (ht : 0 < t) : r₁ * r₂ ≠ (t : ℂ) := by
  intro h
  have hre : r₁.re * r₂.re - r₁.im * r₂.im = t := by
    have := congrArg Complex.re h; simpa [Complex.mul_re] using this
  have him : r₁.re * r₂.im + r₁.im * r₂.re = 0 := by
    have := congrArg Complex.im h; simpa [Complex.mul_im] using this
  have hmul_im : r₁.re * r₂.re * r₂.im = - r₂.re ^ 2 * r₁.im := by linear_combination r₂.re * him
  have hneg : r₁.re * r₂.re ≤ 0 := by nlinarith [sq_nonneg r₂.re]
  nlinarith

/-- Quadratic polynomial `a + b z + c z²` nonvanishing for `Im z ≥ 0` satisfies `a ≠ t * c` for `t > 0`. -/
lemma quad_ne_pos_mul {a b c : ℂ} {t : ℝ} (ht : 0 < t)
    (hnz : ∀ z : ℂ, 0 ≤ z.im → a + b * z + c * z ^ 2 ≠ 0) :
    a ≠ (t : ℂ) * c := by
  intro heq
  by_cases hc : c = 0
  · have ha : a = 0 := by simpa [hc] using heq
    exact hnz 0 (by simp) (by simp [ha])
  · let Δ : ℂ := b ^ 2 - 4 * c * a
    have hex_s : ∃ s : ℂ, s ^ 2 = Δ := by
      let m : ℝ := Real.sqrt (Δ.re ^ 2 + Δ.im ^ 2)
      have hm_nn : 0 ≤ m := Real.sqrt_nonneg _
      have hm_sq : m ^ 2 = Δ.re ^ 2 + Δ.im ^ 2 := Real.sq_sqrt (by positivity)
      have hm_ge : |Δ.re| ≤ m := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Δ.im])
      have h1 : 0 ≤ (m + Δ.re) / 2 := by linarith [(abs_le.mp hm_ge).1]
      have h2 : 0 ≤ (m - Δ.re) / 2 := by linarith [(abs_le.mp hm_ge).2]
      let p : ℝ := Real.sqrt ((m + Δ.re) / 2)
      let q : ℝ := if 0 ≤ Δ.im then Real.sqrt ((m - Δ.re) / 2) else -Real.sqrt ((m - Δ.re) / 2)
      refine ⟨⟨p, q⟩, ?_⟩
      apply Complex.ext
      · rw [sq, Complex.mul_re]
        change p * p - q * q = Δ.re
        have hp2 : p * p = (m + Δ.re) / 2 := by dsimp [p]; rw [← sq, Real.sq_sqrt h1]
        have hq2 : q * q = (m - Δ.re) / 2 := by
          dsimp [q]; split_ifs <;> [rw [← sq, Real.sq_sqrt h2]; rw [← sq, neg_sq, Real.sq_sqrt h2]]
        linarith
      · rw [sq, Complex.mul_im]
        change p * q + q * p = Δ.im
        have hpq2 : (2 * p * q) ^ 2 = Δ.im ^ 2 := by
          have hp2 : p ^ 2 = (m + Δ.re) / 2 := Real.sq_sqrt h1
          have hq2 : q ^ 2 = (m - Δ.re) / 2 := by
            dsimp [q]; split_ifs <;> [rw [Real.sq_sqrt h2]; rw [neg_sq, Real.sq_sqrt h2]]
          nlinarith
        have hsign : 0 ≤ (2 * p * q) * Δ.im := by
          have hp_nn : 0 ≤ p := Real.sqrt_nonneg _
          dsimp [q]; split_ifs with hdi
          · exact mul_nonneg (by positivity) hdi
          · push Not at hdi
            calc 0 ≤ (2 * p * Real.sqrt ((m - Δ.re) / 2)) * (-Δ.im) :=
                  mul_nonneg (by positivity) (by linarith)
              _ = (2 * p * -Real.sqrt ((m - Δ.re) / 2)) * Δ.im := by ring
        have hor : 2 * p * q = Δ.im ∨ 2 * p * q = -Δ.im := sq_eq_sq_iff_eq_or_eq_neg.mp hpq2
        have : 2 * p * q = Δ.im := by
          rcases hor with h | h
          · exact h
          · rw [h] at hsign
            have him0 : Δ.im = 0 := by nlinarith
            rw [h, him0, neg_zero]
        linarith
    obtain ⟨s, hs⟩ := hex_s
    let r₁ : ℂ := (-b + s) / (2 * c)
    let r₂ : ℂ := (-b - s) / (2 * c)
    have h2c : (2 * c : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hc
    have hfac (z : ℂ) : a + b * z + c * z ^ 2 = c * (z - r₁) * (z - r₂) := by
      dsimp only [r₁, r₂]; field_simp [h2c]; dsimp only [Δ] at hs; linear_combination hs
    have h1 : r₁.im < 0 := by
      by_contra hge; push Not at hge
      exact hnz r₁ hge (by rw [hfac r₁]; simp)
    have h2 : r₂.im < 0 := by
      by_contra hge; push Not at hge
      exact hnz r₂ hge (by rw [hfac r₂]; simp)
    have hprod : r₁ * r₂ = (t : ℂ) := by
      have : r₁ * r₂ = a / c := by
        dsimp only [r₁, r₂]; field_simp [h2c]; dsimp only [Δ] at hs; linear_combination -hs
      rw [this, heq, mul_div_cancel_right₀ _ hc]
    exact no_pos_real_prod_of_im_neg h1 h2 ht hprod

end MatrixHelpers

section ForestMatPoly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Matrix indexed by the blocks of a partition `cs`, equal to `I_c + C_F M C_Fᵀ`. -/
def partMat (cs : Finset (Finset V)) (M : Matrix V V ℂ) :
    Matrix {C : Finset V // C ∈ cs} {C : Finset V // C ∈ cs} ℂ :=
  Matrix.of fun C₁ C₂ =>
    (if C₁ = C₂ then 1 else 0) + ∑ u ∈ C₁.val, ∑ v ∈ C₂.val, M u v

/-- Rooted-forest matrix polynomial `∑_{F ⊆ E acyclic} w^F det(I_c + C_F M C_Fᵀ)`. -/
noncomputable def forestMatPoly (E : List (WEdge V)) (M : Matrix V V ℂ) : ℂ :=
  ∑ F : Finset (Fin E.length),
    @ite ℂ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
      ((edgeWeight E F : ℂ) * (partMat (compSets (edgeSub E F)) M).det) 0

/-- Difference rank-one matrix `(e_i - e_j)(e_i - e_j)ᵀ`. -/
def diffRank1 (i j : V) : Matrix V V ℂ :=
  Matrix.vecMulVec (diffVec i j) (diffVec i j)

/-- Single-vertex diagonal rank-one matrix `e_i e_iᵀ`. -/
def unitRank1 (i : V) : Matrix V V ℂ :=
  Matrix.vecMulVec (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)

/-- The exact partition-block determinant recurrence for adding `t (e_i - e_j)(e_i - e_j)ᵀ`. -/
lemma partMat_transvection_diff (cs : Finset (Finset V))
    (hdisj : (cs : Set (Finset V)).PairwiseDisjoint id)
    (hcov : ∀ v : V, ∃ C ∈ cs, v ∈ C)
    (i j : V) (t : ℂ) (M : Matrix V V ℂ)
    {C₁ C₂ : {C : Finset V // C ∈ cs}} (h1 : i ∈ C₁.val) (h2 : j ∈ C₂.val) (hne : C₁ ≠ C₂) :
    let cs' := insert (C₁.val ∪ C₂.val) ((cs.erase C₁.val).erase C₂.val)
    (partMat cs (M + t • diffRank1 i j)).det -
      t * ((partMat cs M).submatrix
        (Subtype.val : {C : {C : Finset V // C ∈ cs} // C ≠ C₁ ∧ C ≠ C₂} → _) Subtype.val).det =
    (partMat cs M).det + t * (partMat cs' M).det := by
  intro cs'
  let dC : {C : Finset V // C ∈ cs} → ℂ := fun C =>
    (if C = C₁ then 1 else 0) - (if C = C₂ then 1 else 0)
  have hsum_diff (C : {C : Finset V // C ∈ cs}) : ∑ u ∈ C.val, diffVec i j u = dC C := by
    have hmem_i : i ∈ C.val ↔ C = C₁ := ⟨fun hi => Subtype.ext (by
      by_contra h; exact Finset.disjoint_left.mp (hdisj C.2 C₁.2 h) hi h1), fun h => h ▸ h1⟩
    have hmem_j : j ∈ C.val ↔ C = C₂ := ⟨fun hj => Subtype.ext (by
      by_contra h; exact Finset.disjoint_left.mp (hdisj C.2 C₂.2 h) hj h2), fun h => h ▸ h2⟩
    simp only [diffVec, Finset.sum_sub_distrib, Finset.sum_ite_eq', dC, hmem_i, hmem_j]
  have hPM_eq : partMat cs (M + t • diffRank1 i j) =
      partMat cs M + t • Matrix.vecMulVec dC dC := by
    ext A B; dsimp [partMat, diffRank1, Matrix.vecMulVec]
    simp_rw [Finset.sum_add_distrib]
    rw [show (∑ u ∈ A.val, ∑ v ∈ B.val, t * (diffVec i j u * diffVec i j v)) =
        t * ((∑ u ∈ A.val, diffVec i j u) * (∑ v ∈ B.val, diffVec i j v)) by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]]
    rw [hsum_diff A, hsum_diff B]; ring
  rw [hPM_eq]
  -- Apply unit-determinant transvection `T = transvection C₁ C₂ 1`.
  let T : Matrix {C : Finset V // C ∈ cs} {C : Finset V // C ∈ cs} ℂ :=
    Matrix.transvection C₁ C₂ 1
  let B := T * partMat cs M * Tᵀ
  have hTB : T * (partMat cs M + t • Matrix.vecMulVec dC dC) * Tᵀ =
      B + t • Matrix.single C₂ C₂ (1 : ℂ) := by
    have hTd : T * Matrix.vecMulVec dC dC * Tᵀ = Matrix.single C₂ C₂ (1 : ℂ) := by
      have hTmul (x : {C : Finset V // C ∈ cs} → ℂ) (a : {C : Finset V // C ∈ cs}) :
          (T.mulVec x) a = x a + if a = C₁ then x C₂ else 0 := by
        dsimp [T]
        rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.single_apply]
        congr 1
        by_cases ha : a = C₁
        · subst ha
          rw [Finset.sum_eq_single C₂]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg ha]
          exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
      have hvec : T.mulVec dC = fun a => if a = C₂ then -1 else 0 := by
        funext a; rw [hTmul]; dsimp [dC]
        by_cases ha1 : a = C₁
        · subst ha1; simp [hne, hne.symm]
        · by_cases ha2 : a = C₂
          · subst ha2; simp [ha1]
          · simp [ha1, ha2]
      ext a b
      calc (T * Matrix.vecMulVec dC dC * Tᵀ) a b
          = (T.mulVec dC) a * (T.mulVec dC) b := by
              dsimp [Matrix.mul_apply, Matrix.vecMulVec, Matrix.transpose_apply,
                Matrix.mulVec, dotProduct]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun u _ => by ring
        _ = (if a = C₂ then (-1 : ℂ) else 0) * (if b = C₂ then -1 else 0) := by rw [hvec]
        _ = (Matrix.single C₂ C₂ (1 : ℂ)) a b := by
              by_cases ha : a = C₂ <;> by_cases hb : b = C₂ <;>
                simp [ha, hb, Matrix.single_apply, Ne.symm]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hTd, B]
  have hdetT : T.det = 1 := Matrix.det_transvection_of_ne C₁ C₂ hne 1
  have hdet_eq : (partMat cs M + t • Matrix.vecMulVec dC dC).det =
      (B + t • Matrix.single C₂ C₂ (1 : ℂ)).det := by
    rw [← hTB, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetT]; ring
  have hdetB : B.det = (partMat cs M).det := by
    dsimp [B]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetT]; ring
  rw [hdet_eq, det_add_single_diag B C₂ t, hdetB]
  -- Compare `B.submatrix val val` (deleting `C₂`) with `partMat cs' M + single ⟨C₁ ∪ C₂⟩ ⟨C₁ ∪ C₂⟩ 1`!
  have hdj12 : Disjoint C₁.val C₂.val := hdisj C₁.2 C₂.2 (fun h => hne (Subtype.ext h))
  let C12 : Finset V := C₁.val ∪ C₂.val
  have hC12_mem : C12 ∈ cs' := Finset.mem_insert_self _ _
  have hC1_n_er : C₁.val ∉ (cs.erase C₁.val).erase C₂.val := fun h =>
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hC2_n_er : C₂.val ∉ (cs.erase C₁.val).erase C₂.val := fun h =>
    (Finset.mem_erase.mp h).1 rfl
  have hC12_n_er : C12 ∉ (cs.erase C₁.val).erase C₂.val := fun h => by
    have hC12_cs : C12 ∈ cs := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    have hne1 : C12 ≠ C₁.val := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1
    exact hne1 (by
      by_contra h'
      exact Finset.disjoint_left.mp (hdisj hC12_cs C₁.2 h') (Finset.mem_union_left _ h1) h1)
  let eqIdx : {C : {C : Finset V // C ∈ cs} // C ≠ C₂} ≃ {D : Finset V // D ∈ cs'} :=
    { toFun := fun ⟨C, hC2⟩ =>
        if hC1 : C = C₁ then ⟨C12, hC12_mem⟩
        else ⟨C.val, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h => hC2 (Subtype.ext h), Finset.mem_erase.mpr ⟨fun h => hC1 (Subtype.ext h), C.2⟩⟩)⟩
      invFun := fun ⟨D, hD⟩ =>
        if h12 : D = C12 then ⟨C₁, hne⟩
        else
          have hmem_er := (Finset.mem_insert.mp hD).resolve_left h12
          have hD2 : D ≠ C₂.val := (Finset.mem_erase.mp hmem_er).1
          have hDcs : D ∈ cs := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem_er)
          ⟨⟨D, hDcs⟩, fun h => hD2 (congrArg Subtype.val h)⟩
      left_inv := fun ⟨C, hC2⟩ => by
        by_cases hC1 : C = C₁
        · subst hC1; simp
        · have hne12 : C.val ≠ C12 := fun h => hC12_n_er (h ▸ Finset.mem_erase.mpr
            ⟨fun h' => hC2 (Subtype.ext h'), Finset.mem_erase.mpr ⟨fun h' => hC1 (Subtype.ext h'), C.2⟩⟩)
          simp [hC1, hne12]
      right_inv := fun ⟨D, hD⟩ => by
        by_cases h12 : D = C12
        · subst h12; simp
        · have hmem_er := (Finset.mem_insert.mp hD).resolve_left h12
          have hD1 : D ≠ C₁.val := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem_er)).1
          have hne1 : (⟨D, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem_er)⟩ :
              {C : Finset V // C ∈ cs}) ≠ C₁ := fun h => hD1 (congrArg Subtype.val h)
          simp [h12, hne1] }
  let p12 : {D : Finset V // D ∈ cs'} := ⟨C12, hC12_mem⟩
  have hB_entry (a b : {C : Finset V // C ∈ cs}) :
      B a b = partMat cs M a b + (if a = C₁ then partMat cs M C₂ b else 0) +
        (if b = C₁ then partMat cs M a C₂ else 0) +
        (if a = C₁ ∧ b = C₁ then partMat cs M C₂ C₂ else 0) := by
    have hTmul (x : Matrix {C : Finset V // C ∈ cs} {C : Finset V // C ∈ cs} ℂ) (u v) :
        (T * x) u v = x u v + if u = C₁ then x C₂ v else 0 := by
      dsimp [T]
      rw [Matrix.transvection, add_mul, one_mul]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
      congr 1
      by_cases hu : u = C₁
      · subst hu
        rw [Finset.sum_eq_single C₂]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hu]
        exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hu]
    dsimp [B]
    rw [Matrix.mul_assoc, hTmul]
    have hR (u v) : (partMat cs M * Tᵀ) u v = partMat cs M u v + if v = C₁ then partMat cs M u C₂ else 0 := by
      calc (partMat cs M * Tᵀ) u v
          = ((partMat cs M * Tᵀ)ᵀ) v u := rfl
        _ = (T * (partMat cs M)ᵀ) v u := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = partMat cs M u v + if v = C₁ then partMat cs M u C₂ else 0 := hTmul (partMat cs M)ᵀ v u
    rw [hR, hR]; split_ifs <;> simp_all <;> ring
  have hsub_eq : (B.submatrix (Subtype.val : {C : {C : Finset V // C ∈ cs} // C ≠ C₂} → _) Subtype.val).det =
      ((partMat cs' M + (1 : ℂ) • Matrix.single p12 p12 (1 : ℂ)).det) := by
    rw [← Matrix.det_reindex_self eqIdx]
    congr 1; ext D₁ D₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, one_mul]
    have hs_p12 : eqIdx.symm p12 = ⟨C₁, hne⟩ := by simp [eqIdx, p12]
    have h_eq12 : eqIdx ⟨C₁, hne⟩ = p12 := by simp [eqIdx, p12]
    have h1_iff : eqIdx.symm D₁ = ⟨C₁, hne⟩ ↔ D₁ = p12 := by
      constructor
      · intro h; have := congrArg eqIdx h; rw [eqIdx.apply_symm_apply, h_eq12] at this; exact this
      · rintro rfl; exact hs_p12
    have h2_iff : eqIdx.symm D₂ = ⟨C₁, hne⟩ ↔ D₂ = p12 := by
      constructor
      · intro h; have := congrArg eqIdx h; rw [eqIdx.apply_symm_apply, h_eq12] at this; exact this
      · rintro rfl; exact hs_p12
    rw [hB_entry]
    by_cases hD1 : D₁ = p12 <;> by_cases hD2 : D₂ = p12
    · subst hD1; subst hD2
      rw [hs_p12]
      simp only [↓reduceIte, Matrix.single_apply_same, and_self]
      dsimp [partMat, p12, C12]
      simp [hdj12, Finset.sum_union, hne, hne.symm, Finset.sum_add_distrib]; ring
    · subst hD1
      have hne2 : (eqIdx.symm D₂).val ≠ C₁ := fun h => hD2 (h2_iff.mp (Subtype.ext h))
      have hne12 : p12 ≠ D₂ := fun h => hD2 h.symm
      have hne_c1 : C₁ ≠ (eqIdx.symm D₂).val := hne2.symm
      have hne_c2 : C₂ ≠ (eqIdx.symm D₂).val := (eqIdx.symm D₂).2.symm
      have hD2_val : D₂.val = (eqIdx.symm D₂).val.val := by
        have h12 : D₂.val ≠ C12 := fun h => hD2 (Subtype.ext h)
        simp [eqIdx, h12]
      rw [hs_p12]
      simp only [↓reduceIte, hne2, and_false, add_zero, Matrix.single_apply, hne12]
      dsimp [partMat]
      rw [if_neg hne12]
      dsimp [p12, C12]
      simp [hne_c1, hne_c2, hdj12, Finset.sum_union, hD2_val]
    · subst hD2
      have hne1 : (eqIdx.symm D₁).val ≠ C₁ := fun h => hD1 (h1_iff.mp (Subtype.ext h))
      have hne12 : D₁ ≠ p12 := hD1
      have hne_c1 : (eqIdx.symm D₁).val ≠ C₁ := hne1
      have hne_c2 : (eqIdx.symm D₁).val ≠ C₂ := (eqIdx.symm D₁).2
      have hD1_val : D₁.val = (eqIdx.symm D₁).val.val := by
        have h12 : D₁.val ≠ C12 := fun h => hD1 (Subtype.ext h)
        simp [eqIdx, h12]
      rw [hs_p12]
      simp only [hne1, ↓reduceIte, false_and, add_zero, Matrix.single_apply, hne12, hne12.symm]
      dsimp [partMat]
      rw [if_neg hne12]
      dsimp [p12, C12]
      simp [hne_c1, hne_c2, hdj12, Finset.sum_union, hD1_val, Finset.sum_add_distrib]
    · have hne1 : (eqIdx.symm D₁).val ≠ C₁ := fun h => hD1 (h1_iff.mp (Subtype.ext h))
      have hne2 : (eqIdx.symm D₂).val ≠ C₁ := fun h => hD2 (h2_iff.mp (Subtype.ext h))
      have hD1_val : D₁.val = (eqIdx.symm D₁).val.val := by
        have h12 : D₁.val ≠ C12 := fun h => hD1 (Subtype.ext h)
        simp [eqIdx, h12]
      have hD2_val : D₂.val = (eqIdx.symm D₂).val.val := by
        have h12 : D₂.val ≠ C12 := fun h => hD2 (Subtype.ext h)
        simp [eqIdx, h12]
      simp only [hne1, hne2, ↓reduceIte, add_zero, Matrix.single_apply, hD1, Ne.symm hD1, false_and, and_self]
      dsimp [partMat]
      have heq_iff : (eqIdx.symm D₁).val = (eqIdx.symm D₂).val ↔ D₁ = D₂ := by
        constructor
        · intro h; exact eqIdx.symm.injective (Subtype.ext h)
        · rintro rfl; rfl
      simp [heq_iff, hD1_val, hD2_val]
  rw [hsub_eq, det_add_single_diag (partMat cs' M) p12 1]
  have hmin_eq :
      ((partMat cs' M).submatrix (Subtype.val : {D : {D : Finset V // D ∈ cs'} // D ≠ p12} → _) Subtype.val).det =
      ((partMat cs M).submatrix (Subtype.val : {C : {C : Finset V // C ∈ cs} // C ≠ C₁ ∧ C ≠ C₂} → _) Subtype.val).det := by
    let e2 : {C : {C : Finset V // C ∈ cs} // C ≠ C₁ ∧ C ≠ C₂} ≃ {D : {D : Finset V // D ∈ cs'} // D ≠ p12} :=
      { toFun := fun ⟨C, hC1, hC2⟩ => ⟨⟨C.val, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h => hC2 (Subtype.ext h), Finset.mem_erase.mpr ⟨fun h => hC1 (Subtype.ext h), C.2⟩⟩)⟩,
          fun h => hC12_n_er (by
            have hval : C.val = C12 := congrArg Subtype.val h
            rw [← hval]; exact Finset.mem_erase.mpr
              ⟨fun h' => hC2 (Subtype.ext h'), Finset.mem_erase.mpr ⟨fun h' => hC1 (Subtype.ext h'), C.2⟩⟩)⟩
        invFun := fun ⟨D, hDp⟩ =>
          have hmem_er := (Finset.mem_insert.mp D.2).resolve_left (fun h => hDp (Subtype.ext h))
          ⟨⟨D.val, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem_er)⟩,
            fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem_er)).1 (congrArg Subtype.val h),
            fun h => (Finset.mem_erase.mp hmem_er).1 (congrArg Subtype.val h)⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Matrix.det_reindex_self e2.symm]
    congr 1; ext ⟨A, _, _⟩ ⟨B, _, _⟩
    dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, partMat, e2]
    simp only [Subtype.ext_iff]
  rw [hmin_eq]; ring

/-- Quadratic expansion of `forestMatPoly E (N + z • (unitRank1 i + unitRank1 j))`. -/
lemma forestMatPoly_shift2 (E : List (WEdge V)) (hc : cleanW E)
    (i j : V) (hfresh : s(i, j) ∉ E.map fun e => s(e.1, e.2.1))
    (hij : i ≠ j) (t : ℝ) (M : Matrix V V ℂ) :
    let N := M + (t : ℂ) • diffRank1 i j
    ∃ b c : ℂ,
      (∀ z : ℂ, forestMatPoly E (N + z • (unitRank1 i + unitRank1 j)) =
        forestMatPoly E N + b * z + c * z ^ 2) ∧
      forestMatPoly ((i, j, t) :: E) M = forestMatPoly E N - (t : ℂ) * c := by
  classical
  intro N
  let sameConn (F : Finset (Fin E.length)) : Prop := (fromEdgeSet (edgeSub E F)).Reachable i j
  let term_c (F : Finset (Fin E.length)) : ℂ :=
    if (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ ¬ sameConn F then
      let cs := compSets (edgeSub E F)
      let Ci : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) i, compSets_mem_iff.mpr ⟨i, rfl⟩⟩
      let Cj : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) j, compSets_mem_iff.mpr ⟨j, rfl⟩⟩
      (edgeWeight E F : ℂ) *
        ((partMat cs M).submatrix
          (Subtype.val : {C : {C : Finset V // C ∈ cs} // C ≠ Ci ∧ C ≠ Cj} → _) Subtype.val).det
    else 0
  let term_b (F : Finset (Fin E.length)) : ℂ :=
    if (fromEdgeSet (edgeSub E F)).IsAcyclic then
      let cs := compSets (edgeSub E F)
      let Ci : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) i, compSets_mem_iff.mpr ⟨i, rfl⟩⟩
      let Cj : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) j, compSets_mem_iff.mpr ⟨j, rfl⟩⟩
      (edgeWeight E F : ℂ) *
        (if sameConn F then
          (2 : ℂ) * ((partMat cs N).submatrix (Subtype.val : {C // C ≠ Ci} → _) Subtype.val).det
         else
          ((partMat cs N).submatrix (Subtype.val : {C // C ≠ Ci} → _) Subtype.val).det +
          ((partMat cs N).submatrix (Subtype.val : {C // C ≠ Cj} → _) Subtype.val).det)
    else 0
  refine ⟨∑ F, term_b F, ∑ F, term_c F, ?_, ?_⟩
  · intro z
    unfold forestMatPoly
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · let cs := compSets (edgeSub E F)
      let Ci : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) i, compSets_mem_iff.mpr ⟨i, rfl⟩⟩
      let Cj : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) j, compSets_mem_iff.mpr ⟨j, rfl⟩⟩
      have hdisj := compSets_pairwise_disjoint (edgeSub E F)
      have hsum_u (C : {C : Finset V // C ∈ cs}) (k : V) (Ck : {C : Finset V // C ∈ cs})
          (hk : k ∈ Ck.val) :
          ∑ u ∈ C.val, (if u = k then (1 : ℂ) else 0) = if C = Ck then 1 else 0 := by
        have hm : k ∈ C.val ↔ C = Ck := ⟨fun h => Subtype.ext (by
          by_contra hn; exact Finset.disjoint_left.mp (hdisj C.property Ck.property hn) h hk),
          fun h => h ▸ hk⟩
        simp [Finset.sum_ite_eq, hm]
      have hPM_shift : partMat cs (N + z • (unitRank1 i + unitRank1 j)) =
          partMat cs N + z • Matrix.single Ci Ci (1 : ℂ) + z • Matrix.single Cj Cj (1 : ℂ) := by
        ext A B
        simp only [partMat, unitRank1, Matrix.vecMulVec, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        have hsing (k : V) (Ck : {C : Finset V // C ∈ cs}) (hk : k ∈ Ck.val) :
            (∑ u ∈ A.val, ∑ v ∈ B.val, z * ((if u = k then (1 : ℂ) else 0) * (if v = k then 1 else 0))) =
            z * (Matrix.single Ck Ck (1 : ℂ) A B) := by
          have : (∑ u ∈ A.val, ∑ v ∈ B.val, z * ((if u = k then (1 : ℂ) else 0) * (if v = k then 1 else 0))) =
              z * ((∑ u ∈ A.val, if u = k then (1 : ℂ) else 0) * (∑ v ∈ B.val, if v = k then (1 : ℂ) else 0)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [this, hsum_u A k Ck hk, hsum_u B k Ck hk]
          by_cases hA : A = Ck <;> by_cases hB : B = Ck <;>
            simp [hA, hB, eq_comm, Matrix.single_apply]
        rw [hsing i Ci (self_mem_compOf _ i), hsing j Cj (self_mem_compOf _ j)]; ring
      have hsame_iff : sameConn F ↔ Ci = Cj := by
        constructor
        · intro hr; exact Subtype.ext (compOf_eq_iff.mpr hr)
        · intro h; exact compOf_eq_iff.mp (congrArg Subtype.val h)
      simp only [hF, ↓reduceIte, term_b, term_c]
      rw [hPM_shift]
      by_cases hs : sameConn F
      · have hCeq : Ci = Cj := hsame_iff.mp hs
        rw [← hCeq]
        have heq_add : partMat cs N + z • Matrix.single Ci Ci (1 : ℂ) + z • Matrix.single Ci Ci (1 : ℂ) =
            partMat cs N + (2 * z) • Matrix.single Ci Ci (1 : ℂ) := by
          ext a b
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [heq_add, det_add_single_diag (partMat cs N) Ci (2 * z)]
        simp only [hs, not_true_eq_false, and_false, ↓reduceIte, add_zero, cs, Ci]
        ring
      · have hCne : Ci ≠ Cj := fun h => hs (hsame_iff.mpr h)
        rw [det_add_single_diag (partMat cs N + z • Matrix.single Ci Ci (1 : ℂ)) Cj z,
            det_add_single_diag (partMat cs N) Ci z]
        let Ci' : {C : {C : Finset V // C ∈ cs} // C ≠ Cj} := ⟨Ci, hCne⟩
        have hsub_add :
            (partMat cs N + z • Matrix.single Ci Ci (1 : ℂ)).submatrix
              (Subtype.val : {C // C ≠ Cj} → _) Subtype.val =
            (partMat cs N).submatrix (Subtype.val : {C // C ≠ Cj} → _) Subtype.val +
              z • Matrix.single Ci' Ci' (1 : ℂ) := by
          ext ⟨a, ha⟩ ⟨b, hb⟩
          dsimp [Matrix.submatrix, Ci']
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
            Subtype.ext_iff]
        rw [hsub_add, det_add_single_diag _ Ci' z]
        -- Note `det((partMat cs N) \ {Ci, Cj}) = det((partMat cs M) \ {Ci, Cj})` since `diffRank1 i j` vanishes outside `{Ci, Cj}`!
        have hmin_eq :
            (((partMat cs N).submatrix (Subtype.val : {C // C ≠ Cj} → _) Subtype.val).submatrix
              (Subtype.val : {x : {C // C ≠ Cj} // x ≠ ⟨Ci, hCne⟩} → _) Subtype.val).det =
            ((partMat cs M).submatrix
              (Subtype.val : {C : {C : Finset V // C ∈ cs} // C ≠ Ci ∧ C ≠ Cj} → _) Subtype.val).det := by
          let e3 : {C : {C : Finset V // C ∈ cs} // C ≠ Ci ∧ C ≠ Cj} ≃
              {x : {C : {C : Finset V // C ∈ cs} // C ≠ Cj} // x ≠ ⟨Ci, hCne⟩} :=
            { toFun := fun ⟨C, h1, h2⟩ => ⟨⟨C, h2⟩, fun h => h1 (congrArg Subtype.val h)⟩
              invFun := fun ⟨⟨C, h2⟩, h1⟩ => ⟨C, fun h => h1 (Subtype.ext h), h2⟩
              left_inv := fun ⟨_, _, _⟩ => rfl
              right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
          rw [← Matrix.det_reindex_self e3.symm]
          congr 1; ext ⟨A, hA1, hA2⟩ ⟨B, hB1, hB2⟩
          have hdi : ∀ x ∈ A.val, diffVec i j x = 0 := fun x hx => by
            have hxi : x ≠ i := fun h => hA1 (Subtype.ext (by
              by_contra hn; exact Finset.disjoint_left.mp (hdisj A.2 Ci.2 hn) (h ▸ hx) (self_mem_compOf _ i)))
            have hxj : x ≠ j := fun h => hA2 (Subtype.ext (by
              by_contra hn; exact Finset.disjoint_left.mp (hdisj A.2 Cj.2 hn) (h ▸ hx) (self_mem_compOf _ j)))
            simp [diffVec, hxi, hxj]
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
            e3, partMat, N, diffRank1, Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul,
            Equiv.coe_fn_symm_mk]
          congr 1
          exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => by
            simp [hdi u hu]
        rw [hmin_eq]; simp [hs]; ring
    · simp [hF, term_b, term_c]
  · -- Prove `forestMatPoly ((i, j, t) :: E) M = forestMatPoly E N - t * ∑ F, term_c F`!
    unfold forestMatPoly
    let e0 : Finset (Fin ((i, j, t) :: E).length) ≃ Finset (Fin E.length) × Bool :=
      { toFun := fun F => (Finset.univ.filter fun k => k.succ ∈ F, (0 : Fin ((i, j, t) :: E).length) ∈ F)
        invFun := fun ⟨F, b⟩ => (if b then {(0 : Fin ((i, j, t) :: E).length)} else ∅) ∪ F.map ⟨Fin.succ, Fin.succ_injective _⟩
        left_inv := fun F => by
          ext k; cases k using Fin.cases with
          | zero => by_cases h : (0 : Fin ((i, j, t) :: E).length) ∈ F <;> simp [h]
          | succ m => by_cases h : (0 : Fin ((i, j, t) :: E).length) ∈ F <;> simp [h, Fin.succ_ne_zero]
        right_inv := fun ⟨F, b⟩ => Prod.ext
          (by ext m; cases b <;> simp [Fin.succ_ne_zero])
          (by cases b <;> simp [Fin.succ_ne_zero]) }
    rw [← Equiv.sum_comp e0.symm]
    rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_bool, add_comm]
    have hsub_f : edgeSub ((i, j, t) :: E) (e0.symm (F, false)) = edgeSub E F := by
      ext e; simp [edgeSub, e0, List.get_eq_getElem]
    have hsub_t : edgeSub ((i, j, t) :: E) (e0.symm (F, true)) = insert s(i, j) (edgeSub E F) := by
      ext e; simp only [edgeSub, e0, Equiv.coe_fn_symm_mk, if_true, Set.mem_setOf_eq,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_map, Function.Embedding.coeFn_mk,
        Set.mem_insert_iff]
      constructor
      · rintro ⟨k, rfl | ⟨m, hm, rfl⟩, rfl⟩
        · left; rfl
        · right; exact ⟨m, hm, by simp [List.get_eq_getElem]⟩
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨m.succ, Or.inr ⟨m, hm, rfl⟩, by simp [List.get_eq_getElem]⟩
    have hwt_f : edgeWeight ((i, j, t) :: E) (e0.symm (F, false)) = edgeWeight E F := by
      unfold edgeWeight; simp [e0, Finset.prod_map, List.get_eq_getElem]
    have hwt_t : edgeWeight ((i, j, t) :: E) (e0.symm (F, true)) = t * edgeWeight E F := by
      unfold edgeWeight
      have hdj : Disjoint ({(0 : Fin ((i, j, t) :: E).length)} : Finset _)
          (F.map ⟨Fin.succ, Fin.succ_injective _⟩) := by simp [Fin.succ_ne_zero]
      change ∏ k ∈ {(0 : Fin ((i, j, t) :: E).length)} ∪ F.map ⟨Fin.succ, Fin.succ_injective _⟩, _ = _
      rw [Finset.prod_union hdj, Finset.prod_singleton, Finset.prod_map]; simp [List.get_eq_getElem]
    rw [hsub_f, hsub_t, hwt_f, hwt_t]
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · let cs := compSets (edgeSub E F)
      let Ci : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) i, compSets_mem_iff.mpr ⟨i, rfl⟩⟩
      let Cj : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) j, compSets_mem_iff.mpr ⟨j, rfl⟩⟩
      have hdisj := compSets_pairwise_disjoint (edgeSub E F)
      have hcov := compSets_cover (edgeSub E F)
      have hins_ac : (fromEdgeSet (insert s(i, j) (edgeSub E F))).IsAcyclic ↔ ¬ sameConn F := by
        have heq : fromEdgeSet (insert s(i, j) (edgeSub E F)) =
            fromEdgeSet (edgeSub E F) ⊔ SimpleGraph.edge i j := by
          rw [Set.insert_eq, Set.union_comm, fromEdgeSet_union]; rfl
        rw [heq, isAcyclic_sup_fromEdgeSet_iff]
        constructor
        · intro ⟨_, h⟩ hr; rcases h hr with h1 | h2
          · exact hij h1
          · obtain ⟨k, _, hk_eq⟩ := ((fromEdgeSet_adj _).mp h2).1
            exact hfresh (List.mem_map.mpr ⟨E.get k, List.get_mem E k, hk_eq⟩)
        · intro hnr; exact ⟨hF, fun hr => (hnr hr).elim⟩
      by_cases hs : sameConn F
      · have hnot_ins : ¬ (fromEdgeSet (insert s(i, j) (edgeSub E F))).IsAcyclic :=
          fun h => (hins_ac.mp h) hs
        have hPM_eq : partMat (compSets (edgeSub E F)) N = partMat (compSets (edgeSub E F)) M := by
          ext A B; dsimp [partMat, N, diffRank1, Matrix.vecMulVec]
          have hzero_d (C : {C : Finset V // C ∈ compSets (edgeSub E F)}) : ∑ u ∈ C.val, diffVec i j u = 0 := by
            have hiff : i ∈ C.val ↔ j ∈ C.val := by
              obtain ⟨w, hwC⟩ := compSets_mem_iff.mp C.2
              rw [← hwC, mem_compOf, mem_compOf]
              exact ⟨fun hi => hi.trans hs, fun hj => hj.trans hs.symm⟩
            simp only [diffVec, Finset.sum_sub_distrib, Finset.sum_ite_eq', hiff]; ring
          have hzero_uv : (∑ u ∈ A.val, ∑ v ∈ B.val, (t : ℂ) * (diffVec i j u * diffVec i j v)) = 0 := by
            have : (∑ u ∈ A.val, ∑ v ∈ B.val, (t : ℂ) * (diffVec i j u * diffVec i j v)) =
                (t : ℂ) * ((∑ u ∈ A.val, diffVec i j u) * (∑ v ∈ B.val, diffVec i j v)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            rw [this, hzero_d A, hzero_d B]; ring
          simp_rw [Finset.sum_add_distrib]
          rw [hzero_uv, add_zero]
        simp [hF, hnot_ins, hPM_eq, term_c, hs]
      · have hCne : Ci ≠ Cj := fun h => hs (compOf_eq_iff.mp (congrArg Subtype.val h))
        have hins_yes : (fromEdgeSet (insert s(i, j) (edgeSub E F))).IsAcyclic := hins_ac.mpr hs
        have hcs_ins : compSets (insert s(i, j) (edgeSub E F)) =
            insert (Ci.val ∪ Cj.val) ((cs.erase Ci.val).erase Cj.val) :=
          compSets_insert_disjoint (edgeSub E F) hij hs
        have hrec := partMat_transvection_diff cs hdisj hcov i j (t : ℂ) M
          (self_mem_compOf _ i) (self_mem_compOf _ j) hCne
        dsimp only [cs, Ci, Cj] at hcs_ins hrec
        have hdet_ins : (partMat (compSets (insert s(i, j) (edgeSub E F))) M).det =
            (partMat (insert (compOf (edgeSub E F) i ∪ compOf (edgeSub E F) j)
              (((compSets (edgeSub E F)).erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) j))) M).det := by
          rw [hcs_ins]
        simp only [hF, hins_yes, ↓reduceIte, term_c, hs, not_false_eq_true, and_self,
          Complex.ofReal_mul]
        rw [hdet_ins]
        linear_combination -(edgeWeight E F : ℂ) * hrec
    · have hnot_ins : ¬ (fromEdgeSet (insert s(i, j) (edgeSub E F))).IsAcyclic :=
        fun h => hF (h.anti (fromEdgeSet_mono (Set.subset_insert _ _)))
      simp [hF, hnot_ins, term_c]

/-- **Main Matrix Real Stability Theorem (`IK Corollary 2.4` / `hokma` Proposition)**:
    for any `cleanW` weighted graph `E` with nonnegative edge weights and any complex matrix `M`
    with `Im(x* M x) > 0` for all `x ≠ 0`, `forestMatPoly E M ≠ 0`. -/
theorem forestMatPoly_ne_zero_of_imPosDef (E : List (WEdge V))
    (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    {M : Matrix V V ℂ} (hM : ImPosDef M) :
    forestMatPoly E M ≠ 0 := by
  induction E generalizing M with
  | nil =>
    unfold forestMatPoly
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv, Finset.sum_singleton]
    have he : edgeSub ([] : List (WEdge V)) ∅ = ∅ := by ext x; simp [edgeSub]
    have hac : (fromEdgeSet (∅ : Set (Sym2 V))).IsAcyclic := by rw [fromEdgeSet_empty]; exact isAcyclic_bot
    rw [he, if_pos hac]; simp only [edgeWeight, Finset.prod_empty, Complex.ofReal_one, one_mul]
    let eV : V ≃ {C : Finset V // C ∈ compSets (∅ : Set (Sym2 V))} :=
      { toFun := fun v => ⟨{v}, by rw [compSets_empty]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
        invFun := fun ⟨C, hC⟩ => by
          rw [compSets_empty] at hC; exact (Finset.mem_image.mp hC).choose
        left_inv := fun v => by
          have h := (Finset.mem_image.mp (show ({v} : Finset V) ∈ Finset.univ.image (fun w => ({w} : Finset V))
            from Finset.mem_image_of_mem _ (Finset.mem_univ v))).choose_spec.2
          exact Finset.singleton_injective h
        right_inv := fun ⟨C, hC⟩ => by
          apply Subtype.ext
          exact (Finset.mem_image.mp (by rwa [compSets_empty] at hC)).choose_spec.2 }
    have hre : (partMat (compSets (∅ : Set (Sym2 V))) M).det = (1 + M).det := by
      rw [← Matrix.det_reindex_self eV.symm]
      congr 1; ext u v
      dsimp [Matrix.reindex_apply, Matrix.submatrix_apply, partMat, eV]
      simp [Matrix.one_apply, Subtype.ext_iff]
    rw [hre]
    refine det_ne_zero_of_imPosDef (fun x hx => ?_)
    rw [im_quad_add, im_quad_one, zero_add]; exact hM x hx
  | cons e E ih =>
    rcases e with ⟨i, j, t⟩
    have hij : i ≠ j := hc.1 (i, j, t) (List.mem_cons_self ..)
    have ht : 0 ≤ t := hw (i, j, t) (List.mem_cons_self ..)
    have hcE : cleanW E := ⟨fun e' h => hc.1 e' (List.mem_cons_of_mem _ h), (List.nodup_cons.mp hc.2).2⟩
    have hwE : ∀ e' ∈ E, 0 ≤ e'.2.2 := fun e' h => hw e' (List.mem_cons_of_mem _ h)
    have hfresh : s(i, j) ∉ E.map fun e => s(e.1, e.2.1) := (List.nodup_cons.mp hc.2).1
    let N : Matrix V V ℂ := M + (t : ℂ) • diffRank1 i j
    have hN : ImPosDef N := fun x hx => by
      let d : V → ℝ := fun v => (if v = i then 1 else 0) - (if v = j then 1 else 0)
      have hdr : diffRank1 i j = Matrix.vecMulVec (fun v => (d v : ℂ)) (fun v => (d v : ℂ)) := by
        ext a b; simp only [diffRank1, diffVec, d, Matrix.vecMulVec, Matrix.of_apply]
        by_cases ha1 : a = i <;> by_cases ha2 : a = j <;> by_cases hb1 : b = i <;> by_cases hb2 : b = j <;>
          simp [ha1, ha2, hb1, hb2, hij, hij.symm]
      change 0 < (∑ u : V, ∑ v : V, star (x u) * (M + (t : ℂ) • diffRank1 i j) u v * x v).im
      rw [im_quad_add, hdr, im_quad_smul_real_rank1 t d x, add_zero]
      exact hM x hx
    rcases lt_or_eq_of_le ht with ht_pos | rfl
    · obtain ⟨b, c, hquad, hrec⟩ := forestMatPoly_shift2 E hcE i j hfresh hij t M
      rw [hrec]
      refine sub_ne_zero.mpr (quad_ne_pos_mul (b := b) ht_pos fun z hz => ?_)
      rw [← hquad z]
      refine ih hcE hwE (fun x hx => ?_)
      change 0 < (∑ u : V, ∑ v : V, star (x u) * (N + z • (unitRank1 i + unitRank1 j)) u v * x v).im
      rw [im_quad_add N (z • (unitRank1 i + unitRank1 j)), smul_add,
          im_quad_add (z • unitRank1 i) (z • unitRank1 j)]
      have h1 : 0 ≤ (∑ u : V, ∑ v : V, star (x u) * (z • unitRank1 i) u v * x v).im := by
        let ei : V → ℝ := fun v => if v = i then 1 else 0
        rw [show unitRank1 i = Matrix.vecMulVec (fun v => (ei v : ℂ)) (fun v => (ei v : ℂ)) by
          ext a b; dsimp [unitRank1, ei, Matrix.vecMulVec]; split_ifs <;> simp]
        rw [im_quad_smul_diag_rank1]; exact mul_nonneg hz (Complex.normSq_nonneg _)
      have h2 : 0 ≤ (∑ u : V, ∑ v : V, star (x u) * (z • unitRank1 j) u v * x v).im := by
        let ej : V → ℝ := fun v => if v = j then 1 else 0
        rw [show unitRank1 j = Matrix.vecMulVec (fun v => (ej v : ℂ)) (fun v => (ej v : ℂ)) by
          ext a b; dsimp [unitRank1, ej, Matrix.vecMulVec]; split_ifs <;> simp]
        rw [im_quad_smul_diag_rank1]; exact mul_nonneg hz (Complex.normSq_nonneg _)
      linarith [hN x hx]
    · obtain ⟨b, c, _, hrec⟩ := forestMatPoly_shift2 E hcE i j hfresh hij 0 M
      rw [hrec]; simpa [N] using ih hcE hwE hM

end ForestMatPoly

section EnergyLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Rayleigh inequality via ε-shift continuity**: if `A(ε) + B(ε) t ≠ 0` for all `ε > 0`
    and `Im t ≥ 0`, with `A(ε) → a + b I` and `B(ε) → c + d I` (`a,b,c,d ∈ ℝ`), then `a d ≤ b c`. -/
lemma rayleigh_of_eps_limit {a b c d : ℝ} {A B : ℝ → ℂ}
    (hAc : Continuous A) (hBc : Continuous B)
    (hA0 : A 0 = (a : ℂ) + (b : ℂ) * Complex.I)
    (hB0 : B 0 = (c : ℂ) + (d : ℂ) * Complex.I)
    (hnz : ∀ ε : ℝ, 0 < ε → ∀ t : ℂ, 0 ≤ t.im → A ε + B ε * t ≠ 0) :
    a * d ≤ b * c := by
  by_contra hlt; push Not at hlt
  have hcd_ne : (c : ℂ) + (d : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hc0 : c = 0 := by simpa using congrArg Complex.re h
    have hd0 : d = 0 := by simpa using congrArg Complex.im h
    rw [hc0, hd0] at hlt; linarith
  have hB0_ne : B 0 ≠ 0 := hB0.symm ▸ hcd_ne
  let t0 : ℂ := -A 0 / B 0
  have ht0_im : 0 < t0.im := by
    dsimp [t0]; rw [hA0, hB0]
    have hns : 0 < c ^ 2 + d ^ 2 := by
      by_contra hle; push Not at hle
      exact hcd_ne (by
        have hc : c = 0 := by nlinarith
        have hd : d = 0 := by nlinarith
        simp [hc, hd])
    have heq : -((a : ℂ) + (b : ℂ) * Complex.I) / ((c : ℂ) + (d : ℂ) * Complex.I) =
        ((-(a * c + b * d) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) +
        (((a * d - b * c) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [div_eq_iff hcd_ne]
      apply Complex.ext <;> (
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
        field_simp [hns.ne']; ring)
    rw [heq]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    exact div_pos (by linarith) hns
  have hcont_B : Filter.Tendsto B (nhds 0) (nhds (B 0)) := hBc.tendsto 0
  have hcont_t : Filter.Tendsto (fun ε => (-A ε / B ε).im) (nhds 0) (nhds t0.im) :=
    (Complex.continuous_im.continuousAt.tendsto).comp
      ((hAc.neg.tendsto 0).div hcont_B hB0_ne)
  have hev_ne : ∀ᶠ ε in nhds 0, B ε ≠ 0 := hcont_B.eventually_ne hB0_ne
  have hev_pos : ∀ᶠ ε in nhds 0, 0 < (-A ε / B ε).im :=
    hcont_t.eventually (isOpen_Ioi.mem_nhds ht0_im)
  have hev_nhds := hev_ne.and hev_pos
  rw [Metric.eventually_nhds_iff] at hev_nhds
  obtain ⟨δ, hδ, hmem⟩ := hev_nhds
  obtain ⟨hBne, htim⟩ := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hzero : A (δ / 2) + B (δ / 2) * (-A (δ / 2) / B (δ / 2)) = 0 := by
    field_simp [hBne]; ring
  exact hnz (δ / 2) (half_pos hδ) (-A (δ / 2) / B (δ / 2)) htim.le hzero

private lemma continuous_forestMatPoly (E : List (WEdge V))
    (f : ℝ → Matrix V V ℂ) (hf : ∀ u v : V, Continuous (fun x => f x u v)) :
    Continuous (fun x => forestMatPoly E (f x)) := by
  unfold forestMatPoly
  refine continuous_finset_sum _ fun F _ => ?_
  by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
  · simp only [hF, ↓reduceIte]
    refine continuous_const.mul ?_
    rw [show (fun x => (partMat (compSets (edgeSub E F)) (f x)).det) =
        fun x => ∑ σ : Equiv.Perm {C : Finset V // C ∈ compSets (edgeSub E F)},
          Equiv.Perm.sign σ • ∏ C, partMat (compSets (edgeSub E F)) (f x) (σ C) C by
      funext x; exact Matrix.det_apply _]
    refine continuous_finset_sum _ fun σ _ => Continuous.zsmul ?_ _
    refine continuous_finset_prod _ fun C _ => ?_
    dsimp [partMat]
    refine continuous_const.add (continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ => hf u v)
  · simp [hF, continuous_const]

/-- Component weight `1 + ∑_{v ∈ C} m v`. -/
def compWeight (m : V → ℝ) (C : Finset V) : ℝ := 1 + ∑ v ∈ C, m v

/-- Unnormalized partition function `R_J(diag m) = ∑_{F acyclic} w^F ∏_C (1 + m(C))`. -/
noncomputable def forestR (E : List (WEdge V)) (m : V → ℝ) : ℝ :=
  ∑ F : Finset (Fin E.length),
    @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
      (edgeWeight E F * ∏ C ∈ compSets (edgeSub E F), compWeight m C) 0

/-- Unnormalized attachment covariance numerator `∑_{F acyclic} w^F 1_{u ~ v} ∏_{C ≠ C(u)} (1 + m(C))`. -/
noncomputable def forestNNum (E : List (WEdge V)) (m : V → ℝ) (u v : V) : ℝ :=
  ∑ F : Finset (Fin E.length),
    @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable u v)
      (Classical.propDecidable _)
      (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) u), compWeight m C) 0

/-- Attachment kernel matrix `N_{uv} = forestNNum E m u v / forestR E m`. -/
noncomputable def forestN (E : List (WEdge V)) (m : V → ℝ) (u v : V) : ℝ :=
  forestNNum E m u v / forestR E m

/-- Numerator of `K = -∂_{m_j} N` times `(forestR)^2`: `b * c - a * d`. -/
noncomputable def forestKNum (E : List (WEdge V)) (m : V → ℝ) (j : V) (r : V → ℝ) : ℝ :=
  let a := forestR E m
  let b := forestNNum E m j j
  let c := ∑ u : V, ∑ v : V, r u * forestNNum E m u v * r v
  let d := ∑ F : Finset (Fin E.length),
    @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
      (edgeWeight E F *
        ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
          (∑ v ∈ C, r v) ^ 2 *
            ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0
  b * c - a * d

private lemma det_diag_add_vecMulVec (β : Type*) [Fintype β] [DecidableEq β]
    (d' u' v' : β → ℂ) :
    (Matrix.diagonal d' + Matrix.vecMulVec u' v').det =
    (∏ i : β, d' i) + ∑ i : β, u' i * v' i * ∏ k ∈ Finset.univ.erase i, d' k := by
  induction hcb : Fintype.card β generalizing β with
  | zero =>
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp hcb
    simp [Matrix.det_isEmpty]
  | succ m ihb =>
    have hne : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    let q : β := Classical.arbitrary β
    have hcm : Fintype.card {x : β // x ≠ q} = m := by
      have hfilt : Finset.univ.filter (fun x : β => x ≠ q) = Finset.univ.erase q := by
        ext x; simp [eq_comm]
      rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ q),
        Finset.card_univ, hcb]; simp
    let M1 := Matrix.diagonal d' + Matrix.vecMulVec u' v'
    have hsplit_row : M1 = M1.updateRow q (d' q • Pi.single q 1 + u' q • v') := by
      ext a b; by_cases ha : a = q
      · subst ha; simp [M1, Matrix.updateRow_self, Matrix.diagonal, Matrix.vecMulVec, Pi.single_apply]
        by_cases hb : q = b <;> simp [hb, Ne.symm]
      · simp [Matrix.updateRow_ne ha]
    have hlin := Matrix.det_updateRow_add M1 q (d' q • Pi.single q 1) (u' q • v')
    have h1 : (M1.updateRow q (d' q • Pi.single q 1)).det =
        d' q * (M1.submatrix (Subtype.val : {x : β // x ≠ q} → β) Subtype.val).det := by
      have hsm := Matrix.det_updateRow_smul M1 q (d' q) (Pi.single q (1 : ℂ))
      rw [hsm]; congr 1
      have hB : (M1.updateRow q (Pi.single q (1 : ℂ))) =
          (M1.updateRow q 0) + (1 : ℂ) • Matrix.single q q (1 : ℂ) := by
        ext a b; by_cases ha : a = q
        · subst ha; simp [Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
        · simp [Matrix.updateRow_ne ha, Matrix.single_apply, Ne.symm ha]
      rw [hB, det_add_single_diag]
      have hz : (M1.updateRow q 0).det = 0 := Matrix.det_eq_zero_of_row_eq_zero q (by simp)
      rw [hz, zero_add, one_mul]
      congr 1; ext ⟨a, ha⟩ ⟨b, hb⟩; simp [Matrix.updateRow_ne ha]
    have h2 : (M1.updateRow q (u' q • v')).det =
        u' q * v' q * ∏ k ∈ Finset.univ.erase q, d' k := by
      have hsm := Matrix.det_updateRow_smul M1 q (u' q) v'
      rw [hsm]
      by_cases huq : u' q = 0
      · simp [huq]
      · let clr (S : Finset β) (_hqS : q ∉ S) : Matrix β β ℂ → Matrix β β ℂ := fun X =>
          Matrix.of fun a b => if a ∈ S then X a b - u' a * v' b else X a b
        have hTmul_gen (a : β) (c : ℂ) (X : Matrix β β ℂ) (x y : β) :
            (Matrix.transvection a q c * X) x y = X x y + if x = a then c * X q y else 0 := by
          rw [Matrix.transvection, add_mul, one_mul]
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
          congr 1
          by_cases hx : x = a
          · subst hx
            rw [Finset.sum_eq_single q]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [if_neg hx]
            exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hx]
        have hdet_clr : ∀ (S : Finset β) (hqS : q ∉ S),
            (clr S hqS (M1.updateRow q v')).det = (M1.updateRow q v').det := by
          intro S; induction S using Finset.induction_on with
          | empty => intro _; congr 1
          | @insert a S haS ihS =>
            intro hqS
            have haq : a ≠ q := fun h => hqS (h ▸ Finset.mem_insert_self a S)
            have hqS' : q ∉ S := fun h => hqS (Finset.mem_insert_of_mem h)
            have hstep : clr (insert a S) hqS (M1.updateRow q v') =
                Matrix.transvection a q (-u' a) * clr S hqS' (M1.updateRow q v') := by
              ext x y
              rw [hTmul_gen a (-u' a)]
              by_cases hxa : x = a
              · subst hxa
                simp [clr, haS, hqS', Matrix.updateRow_self]; ring
              · simp [clr, hxa]
            rw [hstep, Matrix.det_mul, Matrix.det_transvection_of_ne a q haq, one_mul, ihS hqS']
        have hall := hdet_clr (Finset.univ.erase q) (Finset.notMem_erase q Finset.univ)
        rw [← hall]
        have hmat : clr (Finset.univ.erase q) (Finset.notMem_erase q Finset.univ) (M1.updateRow q v') =
            (Matrix.diagonal d').updateRow q v' := by
          ext a b; by_cases ha : a = q
          · subst ha; simp [clr, Matrix.updateRow_self]
          · simp [clr, ha, M1, Matrix.vecMulVec]
        rw [hmat]
        rw [Matrix.det_apply]
        rw [Finset.sum_eq_single (1 : Equiv.Perm β)]
        · simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.sign_one, one_smul]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q), Matrix.updateRow_self]
          have hpr : ∏ x ∈ Finset.univ.erase q, ((Matrix.diagonal d').updateRow q v') x x =
              ∏ x ∈ Finset.univ.erase q, d' x :=
            Finset.prod_congr rfl fun x hx => by
              simp [Matrix.updateRow_ne (Finset.ne_of_mem_erase hx), Matrix.diagonal]
          rw [hpr]; ring
        · intro σ _ hσ
          have hex : ∃ i : β, i ≠ q ∧ σ.symm i ≠ i := by
            by_contra hall'; push Not at hall'
            apply hσ; ext x
            by_cases hx : x = q
            · subst hx; by_contra hne
              have := hall' (σ q) hne
              exact hne (by simpa using this.symm)
            · have := hall' x hx; exact (congrArg σ this).symm.trans (σ.apply_symm_apply x)
          obtain ⟨i, hiq, hsi⟩ := hex
          have h0 : ((Matrix.diagonal d').updateRow q v') (σ (σ.symm i)) (σ.symm i) = 0 := by
            rw [Equiv.apply_symm_apply, Matrix.updateRow_ne hiq, Matrix.diagonal_apply_ne _ hsi.symm]
          have hp : ∏ j : β, ((Matrix.diagonal d').updateRow q v') (σ j) j = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) h0
          rw [hp, smul_zero]
        · simp
    change M1.det = _
    rw [hsplit_row, hlin, h1, h2]
    have hsub_eq : M1.submatrix (Subtype.val : {x : β // x ≠ q} → β) Subtype.val =
        Matrix.diagonal (d' ∘ Subtype.val) + Matrix.vecMulVec (u' ∘ Subtype.val) (v' ∘ Subtype.val) := by
      ext ⟨a, _⟩ ⟨b, _⟩; simp [M1, Matrix.diagonal, Matrix.vecMulVec, Subtype.ext_iff]
    rw [hsub_eq, ihb {x : β // x ≠ q} (d' ∘ Subtype.val) (u' ∘ Subtype.val) (v' ∘ Subtype.val) hcm]
    have hprod_er : ∏ i : {x : β // x ≠ q}, d' i.val = ∏ k ∈ Finset.univ.erase q, d' k :=
      Finset.prod_bij (fun x _ => x.val)
        (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hsum_er :
        d' q * ∑ i : {x : β // x ≠ q}, u' i.val * v' i.val * ∏ k ∈ Finset.univ.erase i, d' k.val =
        ∑ i ∈ Finset.univ.erase q, u' i * v' i * ∏ k ∈ Finset.univ.erase i, d' k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x.val)
        (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => ?_)
      have hq_mem : q ∈ Finset.univ.erase x.val := Finset.mem_erase.mpr ⟨x.2.symm, Finset.mem_univ q⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase x.val) d' hq_mem]
      have hp : ∏ k ∈ Finset.univ.erase x, d' k.val =
          ∏ k ∈ (Finset.univ.erase x.val).erase q, d' k :=
        Finset.prod_bij (fun y _ => y.val)
          (fun y hy => Finset.mem_erase.mpr ⟨y.2, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h), Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hp]; ring
    simp only [Function.comp_apply]
    rw [mul_add, hprod_er, hsum_er,
        ← Finset.mul_prod_erase Finset.univ d' (Finset.mem_univ q),
        ← Finset.add_sum_erase Finset.univ (fun i => u' i * v' i * ∏ k ∈ Finset.univ.erase i, d' k)
          (Finset.mem_univ q)]
    ring

private lemma det_diag_add_smul_vecMulVec (α : Type*) [Fintype α] [DecidableEq α]
    (d v : α → ℂ) (t : ℂ) :
    (Matrix.diagonal d + t • Matrix.vecMulVec v v).det =
    (∏ i : α, d i) + t * ∑ i : α, v i ^ 2 * ∏ k ∈ Finset.univ.erase i, d k := by
  have h := det_diag_add_vecMulVec α d (fun i => t * v i) v
  have hmat : Matrix.diagonal d + Matrix.vecMulVec (fun i => t * v i) v =
      Matrix.diagonal d + t • Matrix.vecMulVec v v := by
    ext i j; simp [Matrix.vecMulVec, mul_assoc]
  rw [hmat] at h; rw [h]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- **Exact 2-direction determinant expansion** of `partMat cs (diag m + s e_j e_jᵀ + t r rᵀ)` over `ℂ`. -/
private lemma det_partMat_diag_rank2 (cs : Finset (Finset V))
    (hdisj : (cs : Set (Finset V)).PairwiseDisjoint id)
    (m : V → ℂ) (r : V → ℝ) (j : V) (Cj : {C : Finset V // C ∈ cs}) (hj : j ∈ Cj.val) (s t : ℂ) :
    let M (s t : ℂ) : Matrix V V ℂ :=
      Matrix.diagonal m + s • unitRank1 j +
        t • Matrix.vecMulVec (fun v => (r v : ℂ)) (fun v => (r v : ℂ))
    let w : {C : Finset V // C ∈ cs} → ℂ := fun C => 1 + ∑ v ∈ C.val, m v
    let rC : {C : Finset V // C ∈ cs} → ℂ := fun C => ∑ v ∈ C.val, (r v : ℂ)
    (partMat cs (M s t)).det =
      (∏ C, w C) +
      s * (∏ C ∈ Finset.univ.erase Cj, w C) +
      t * (∑ C, rC C ^ 2 * ∏ C' ∈ Finset.univ.erase C, w C') +
      s * t * (∑ C ∈ Finset.univ.erase Cj, rC C ^ 2 * ∏ C' ∈ (Finset.univ.erase Cj).erase C, w C') := by
  intro M w rC
  -- Apply `det_diag_add_smul_vecMulVec` and `det_add_single_diag` to `partMat cs (M s t)`!
  have hPM : partMat cs (M s t) =
      (Matrix.diagonal w + t • Matrix.vecMulVec rC rC) + s • Matrix.single Cj Cj (1 : ℂ) := by
    ext A B
    simp only [partMat, M, w, rC, unitRank1, Matrix.vecMulVec, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    have hdiag : (if A = B then (1 : ℂ) else 0) +
        ∑ u ∈ A.val, ∑ v ∈ B.val, Matrix.diagonal m u v =
        Matrix.diagonal w A B := by
      by_cases hAB : A = B
      · subst hAB; dsimp [w]
        rw [if_pos rfl, Matrix.diagonal_apply_eq]
        congr 1; refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.sum_eq_single u]
        · exact Matrix.diagonal_apply_eq m u
        · intro v _ huv; exact Matrix.diagonal_apply_ne m huv.symm
        · intro hnu; exact (hnu hu).elim
      · simp only [hAB, ↓reduceIte, zero_add, Matrix.diagonal_apply_ne _ hAB]
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        have hne : u ≠ v := fun h => Finset.disjoint_left.mp (hdisj A.2 B.2 (fun he => hAB (Subtype.ext he))) hu (h ▸ hv)
        simp [Matrix.diagonal_apply_ne _ hne]
    have htr : (∑ u ∈ A.val, ∑ v ∈ B.val, t * ((r u : ℂ) * (r v : ℂ))) =
        t * ((∑ u ∈ A.val, (r u : ℂ)) * (∑ v ∈ B.val, (r v : ℂ))) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hsj : (∑ u ∈ A.val, ∑ v ∈ B.val, s * ((if u = j then (1 : ℂ) else 0) * (if v = j then 1 else 0))) =
        s * Matrix.single Cj Cj (1 : ℂ) A B := by
      have hm (C : {C : Finset V // C ∈ cs}) : j ∈ C.val ↔ C = Cj :=
        ⟨fun h => Subtype.ext (by by_contra hn; exact Finset.disjoint_left.mp (hdisj C.2 Cj.2 hn) h hj), fun h => h ▸ hj⟩
      have : (∑ u ∈ A.val, ∑ v ∈ B.val, s * ((if u = j then (1 : ℂ) else 0) * (if v = j then 1 else 0))) =
          s * ((∑ u ∈ A.val, if u = j then (1 : ℂ) else 0) * (∑ v ∈ B.val, if v = j then (1 : ℂ) else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [this, Finset.sum_ite_eq', Finset.sum_ite_eq']
      by_cases hA : A = Cj <;> by_cases hB : B = Cj
      · subst hA; subst hB; simp [hj, Matrix.single_apply]
      · subst hA; have hnb : j ∉ B.val := fun h => hB ((hm B).mp h)
        simp [hj, hnb, Matrix.single_apply, Ne.symm hB]
      · subst hB; have hna : j ∉ A.val := fun h => hA ((hm A).mp h)
        simp [hj, hna, Matrix.single_apply, Ne.symm hA]
      · have hna : j ∉ A.val := fun h => hA ((hm A).mp h)
        have hnb : j ∉ B.val := fun h => hB ((hm B).mp h)
        simp [hna, hnb, Matrix.single_apply, Ne.symm hA]
    rw [htr, hsj]; linear_combination hdiag
  rw [hPM, det_add_single_diag _ Cj s, det_diag_add_smul_vecMulVec _ w rC t]
  have hsub_eq :
      (Matrix.diagonal w + t • Matrix.vecMulVec rC rC).submatrix
        (Subtype.val : {C // C ≠ Cj} → _) Subtype.val =
      Matrix.diagonal (w ∘ Subtype.val) + t • Matrix.vecMulVec (rC ∘ Subtype.val) (rC ∘ Subtype.val) := by
    ext ⟨a, _⟩ ⟨b, _⟩
    dsimp [Matrix.submatrix, Matrix.diagonal, Matrix.vecMulVec]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Subtype.ext_iff, Function.comp_apply]
  rw [hsub_eq, det_diag_add_smul_vecMulVec _ (w ∘ Subtype.val) (rC ∘ Subtype.val) t]
  have hp_er : ∏ C : {C // C ≠ Cj}, w C.val = ∏ C ∈ Finset.univ.erase Cj, w C :=
    Finset.prod_bij (fun C _ => C.val)
      (fun C _ => Finset.mem_erase.mpr ⟨C.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun C hC => ⟨⟨C, (Finset.mem_erase.mp hC).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hs_er :
      ∑ C : {C // C ≠ Cj}, rC C.val ^ 2 * ∏ C' ∈ Finset.univ.erase C, w C'.val =
      ∑ C ∈ Finset.univ.erase Cj, rC C ^ 2 * ∏ C' ∈ (Finset.univ.erase Cj).erase C, w C' :=
    Finset.sum_bij (fun C _ => C.val)
      (fun C _ => Finset.mem_erase.mpr ⟨C.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun C hC => ⟨⟨C, (Finset.mem_erase.mp hC).1⟩, Finset.mem_univ _, rfl⟩)
      (fun C _ => by
        congr 1
        exact Finset.prod_bij (fun C' _ => C'.val)
          (fun C' hC' => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hC').1 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨C'.2, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun D hD => ⟨⟨D, (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).1⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hD).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl))
  dsimp only [Function.comp_apply]
  rw [hp_er, hs_er]; ring

/-- **Rayleigh inequality for the attachment kernel (`forestKNum ≥ 0`)**:
    for any `cleanW` nonnegative graph `E`, vertex weights `m ≥ 0`, `j : V`, and `r : V → ℝ`,
    we have `forestKNum E m j r ≥ 0` (i.e., `rᵀ K r ≥ 0` for `K = -∂_{m_j} N`)! -/
theorem forestKNum_nonneg (E : List (WEdge V)) (hc : cleanW E)
    (hw : ∀ e ∈ E, 0 ≤ e.2.2) (m : V → ℝ) (j : V) (r : V → ℝ) :
    0 ≤ forestKNum E m j r := by
  classical
  let a := forestR E m
  let b := forestNNum E m j j
  let c := ∑ u : V, ∑ v : V, r u * forestNNum E m u v * r v
  let d := ∑ F : Finset (Fin E.length),
    @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
      (edgeWeight E F *
        ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
          (∑ v ∈ C, r v) ^ 2 *
            ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0
  have hc_eq : c = ∑ F : Finset (Fin E.length),
      @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
        (edgeWeight E F *
          ∑ C ∈ compSets (edgeSub E F),
            (∑ v ∈ C, r v) ^ 2 * ∏ C' ∈ (compSets (edgeSub E F)).erase C, compWeight m C') 0 := by
    dsimp [c, forestNNum]
    have hsw : ∑ u : V, ∑ v : V, r u * (∑ F, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable u v) (Classical.propDecidable _)
        (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) u), compWeight m C) 0) * r v =
      ∑ F : Finset (Fin E.length), ∑ u : V, ∑ v : V,
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable u v)
          (Classical.propDecidable _)
          (edgeWeight E F * (r u * r v) * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) u), compWeight m C) 0 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      calc (∑ u : V, ∑ v : V, ∑ F : Finset (Fin E.length),
              r u * @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable u v)
                (Classical.propDecidable _)
                (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) u), compWeight m C) 0 * r v)
          = ∑ u : V, ∑ F : Finset (Fin E.length), ∑ v : V,
              r u * @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable u v)
                (Classical.propDecidable _)
                (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) u), compWeight m C) 0 * r v :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ F : Finset (Fin E.length), ∑ u : V, ∑ v : V,
              r u * @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable u v)
                (Classical.propDecidable _)
                (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) u), compWeight m C) 0 * r v :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> ring
    rw [hsw]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · simp only [hF, true_and, ↓reduceIte, Finset.mul_sum]
      have hdisj := compSets_pairwise_disjoint (edgeSub E F)
      have hcov := compSets_cover (edgeSub E F)
      have hpart_sum : ∑ u : V, ∑ v : V,
          @ite ℝ ((fromEdgeSet (edgeSub E F)).Reachable u v) (Classical.propDecidable _)
            (edgeWeight E F * (r u * r v) * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) u), compWeight m C) 0 =
          ∑ C ∈ compSets (edgeSub E F), ∑ u ∈ C, ∑ v ∈ C,
            edgeWeight E F * (r u * r v) * ∏ C' ∈ (compSets (edgeSub E F)).erase C, compWeight m C' := by
        let f : V → ℝ := fun u => ∑ v : V,
          @ite ℝ ((fromEdgeSet (edgeSub E F)).Reachable u v) (Classical.propDecidable _)
            (edgeWeight E F * (r u * r v) * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) u), compWeight m C) 0
        have hbi : (Finset.univ : Finset V) = (compSets (edgeSub E F)).biUnion id := by
          ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]; exact hcov u
        have hpart_u : (∑ u : V, f u) = ∑ C ∈ compSets (edgeSub E F), ∑ u ∈ C, f u := by
          rw [hbi]
          exact Finset.sum_biUnion fun a ha b hb hab => hdisj ha hb hab
        change (∑ u : V, f u) = _
        rw [hpart_u]
        refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun u hu => ?_
        dsimp [f]
        have hcu : compOf (edgeSub E F) u = C := compSets_eq_of_mem hC hu
        have hmem_iff (v : V) : (fromEdgeSet (edgeSub E F)).Reachable u v ↔ v ∈ C := by
          rw [← hcu, mem_compOf]
        rw [hcu, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp [hmem_iff v]) (fun _ _ => rfl)
      rw [hpart_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      have : (∑ u ∈ C, ∑ v ∈ C, r u * r v) = (∑ v ∈ C, r v) ^ 2 := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      calc ∑ u ∈ C, ∑ v ∈ C, edgeWeight E F * (r u * r v) * ∏ C' ∈ (compSets (edgeSub E F)).erase C, compWeight m C'
          = edgeWeight E F * (∑ u ∈ C, ∑ v ∈ C, r u * r v) * ∏ C' ∈ (compSets (edgeSub E F)).erase C, compWeight m C' := by
              rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = edgeWeight E F * ((∑ v ∈ C, r v) ^ 2 * ∏ C' ∈ (compSets (edgeSub E F)).erase C, compWeight m C') := by
              rw [this]; ring
    · simp [hF]
  let M_eps (ε : ℝ) (s t : ℂ) : Matrix V V ℂ :=
    Matrix.diagonal (fun v => (m v : ℂ)) + (ε * Complex.I) • (1 : Matrix V V ℂ) +
      s • unitRank1 j + t • Matrix.vecMulVec (fun v => (r v : ℂ)) (fun v => (r v : ℂ))
  let A (ε : ℝ) : ℂ := forestMatPoly E (M_eps ε Complex.I 0)
  let B (ε : ℝ) : ℂ := forestMatPoly E (M_eps ε Complex.I 1) - A ε
  have hM_eq (ε : ℝ) (s t : ℂ) :
      forestMatPoly E (M_eps ε s t) =
      forestMatPoly E (M_eps ε 0 0) +
      s * (forestMatPoly E (M_eps ε 1 0) - forestMatPoly E (M_eps ε 0 0)) +
      t * (forestMatPoly E (M_eps ε 0 1) - forestMatPoly E (M_eps ε 0 0)) +
      s * t * (forestMatPoly E (M_eps ε 1 1) - forestMatPoly E (M_eps ε 1 0) -
        forestMatPoly E (M_eps ε 0 1) + forestMatPoly E (M_eps ε 0 0)) := by
    have hdet_eq (s' t' : ℂ) : ∀ F : Finset (Fin E.length),
        (partMat (compSets (edgeSub E F)) (M_eps ε s' t')).det =
        (partMat (compSets (edgeSub E F)) (M_eps ε 0 0)).det +
        s' * ((partMat (compSets (edgeSub E F)) (M_eps ε 1 0)).det - (partMat (compSets (edgeSub E F)) (M_eps ε 0 0)).det) +
        t' * ((partMat (compSets (edgeSub E F)) (M_eps ε 0 1)).det - (partMat (compSets (edgeSub E F)) (M_eps ε 0 0)).det) +
        s' * t' * ((partMat (compSets (edgeSub E F)) (M_eps ε 1 1)).det -
          (partMat (compSets (edgeSub E F)) (M_eps ε 1 0)).det -
          (partMat (compSets (edgeSub E F)) (M_eps ε 0 1)).det +
          (partMat (compSets (edgeSub E F)) (M_eps ε 0 0)).det) := by
      intro F
      let cs := compSets (edgeSub E F)
      let Cj : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) j, compSets_mem_iff.mpr ⟨j, rfl⟩⟩
      have hdet_s (u v : ℂ) :
          (partMat cs (M_eps ε u v)).det =
          (∏ C : {C : Finset V // C ∈ cs}, (1 + ∑ x ∈ C.val, ((m x : ℂ) + ε * Complex.I))) +
          u * (∏ C ∈ Finset.univ.erase Cj, (1 + ∑ x ∈ C.val, ((m x : ℂ) + ε * Complex.I))) +
          v * (∑ C : {C : Finset V // C ∈ cs}, (∑ x ∈ C.val, (r x : ℂ)) ^ 2 *
            ∏ C' ∈ Finset.univ.erase C, (1 + ∑ x ∈ C'.val, ((m x : ℂ) + ε * Complex.I))) +
          u * v * (∑ C ∈ Finset.univ.erase Cj, (∑ x ∈ C.val, (r x : ℂ)) ^ 2 *
            ∏ C' ∈ (Finset.univ.erase Cj).erase C, (1 + ∑ x ∈ C'.val, ((m x : ℂ) + ε * Complex.I))) := by
        have hMeq : M_eps ε u v =
            Matrix.diagonal (fun x => (m x : ℂ) + ε * Complex.I) + u • unitRank1 j +
              v • Matrix.vecMulVec (fun x => (r x : ℂ)) (fun x => (r x : ℂ)) := by
          ext p q; by_cases hpq : p = q
          · subst hpq; simp [M_eps, Matrix.diagonal]
          · simp [M_eps, Matrix.diagonal, hpq]
        rw [hMeq]
        exact det_partMat_diag_rank2 cs (compSets_pairwise_disjoint _)
          (fun x => (m x : ℂ) + ε * Complex.I) r j Cj (self_mem_compOf _ j) u v
      rw [hdet_s s' t', hdet_s 0 0, hdet_s 1 0, hdet_s 0 1, hdet_s 1 1]; ring
    unfold forestMatPoly
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · simp only [hF, ↓reduceIte]; rw [hdet_eq s t]; ring
    · simp [hF]
  have hlin_eq (ε : ℝ) (t : ℂ) : A ε + B ε * t = forestMatPoly E (M_eps ε Complex.I t) := by
    dsimp [A, B]
    rw [hM_eq ε Complex.I t, hM_eq ε Complex.I 0, hM_eq ε Complex.I 1]; ring
  have hA0 : A 0 = (a : ℂ) + (b : ℂ) * Complex.I := by
    dsimp [A, forestMatPoly, a, b, forestR, forestNNum]
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · let cs := compSets (edgeSub E F)
      let Cj : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) j, compSets_mem_iff.mpr ⟨j, rfl⟩⟩
      have hM0 : M_eps 0 Complex.I 0 =
          Matrix.diagonal (fun v => (m v : ℂ)) + Complex.I • unitRank1 j +
            (0 : ℂ) • Matrix.vecMulVec (fun v => (r v : ℂ)) (fun v => (r v : ℂ)) := by
        ext u v; simp [M_eps]
      rw [if_pos hF, if_pos hF, if_pos ⟨hF, .rfl⟩, hM0,
          det_partMat_diag_rank2 cs (compSets_pairwise_disjoint _) (fun v => (m v : ℂ)) r j Cj (self_mem_compOf _ j) Complex.I 0]
      have hp1 : ∏ C : {C : Finset V // C ∈ cs}, (1 + ∑ v ∈ C.val, (m v : ℂ)) =
          ∏ C ∈ cs, (1 + ∑ v ∈ C, (m v : ℂ)) :=
        Finset.prod_bij (fun C _ => C.val) (fun C _ => C.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun C hC => ⟨⟨C, hC⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have hp2 : ∏ C ∈ Finset.univ.erase Cj, (1 + ∑ v ∈ C.val, (m v : ℂ)) =
          ∏ C ∈ cs.erase Cj.val, (1 + ∑ v ∈ C, (m v : ℂ)) :=
        Finset.prod_bij (fun C _ => C.val)
          (fun C hC => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hC).1 (Subtype.ext h), C.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun C hC => ⟨⟨C, Finset.mem_of_mem_erase hC⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hC).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      simp only [zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_prod, compWeight]
      rw [hp1, hp2]; dsimp [Cj]; simp [Complex.ofReal_add, Complex.ofReal_sum]; ring
    · simp [hF]
  have hB0 : B 0 = (c : ℂ) + (d : ℂ) * Complex.I := by
    dsimp [B, A, forestMatPoly, d]
    rw [hc_eq, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · let cs := compSets (edgeSub E F)
      let Cj : {C : Finset V // C ∈ cs} := ⟨compOf (edgeSub E F) j, compSets_mem_iff.mpr ⟨j, rfl⟩⟩
      have hM1 : M_eps 0 Complex.I 1 =
          Matrix.diagonal (fun v => (m v : ℂ)) + Complex.I • unitRank1 j +
            (1 : ℂ) • Matrix.vecMulVec (fun v => (r v : ℂ)) (fun v => (r v : ℂ)) := by
        ext u v; simp [M_eps]
      have hM0 : M_eps 0 Complex.I 0 =
          Matrix.diagonal (fun v => (m v : ℂ)) + Complex.I • unitRank1 j +
            (0 : ℂ) • Matrix.vecMulVec (fun v => (r v : ℂ)) (fun v => (r v : ℂ)) := by
        ext u v; simp [M_eps]
      rw [if_pos hF, if_pos hF, if_pos hF, if_pos hF, hM1, hM0,
          det_partMat_diag_rank2 cs (compSets_pairwise_disjoint _) (fun v => (m v : ℂ)) r j Cj (self_mem_compOf _ j) Complex.I 1,
          det_partMat_diag_rank2 cs (compSets_pairwise_disjoint _) (fun v => (m v : ℂ)) r j Cj (self_mem_compOf _ j) Complex.I 0]
      have hs1 :
          ∑ C : {C : Finset V // C ∈ cs}, (∑ v ∈ C.val, (r v : ℂ)) ^ 2 *
            ∏ C' ∈ Finset.univ.erase C, (1 + ∑ v ∈ C'.val, (m v : ℂ)) =
          ∑ C ∈ cs, (∑ v ∈ C, (r v : ℂ)) ^ 2 *
            ∏ C' ∈ cs.erase C, (1 + ∑ v ∈ C', (m v : ℂ)) :=
        Finset.sum_bij (fun C _ => C.val) (fun C _ => C.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun C hC => ⟨⟨C, hC⟩, Finset.mem_univ _, rfl⟩)
          (fun C _ => by
            congr 1
            exact Finset.prod_bij (fun C' _ => C'.val)
              (fun C' hC' => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hC').1 (Subtype.ext h), C'.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun D hD => ⟨⟨D, Finset.mem_of_mem_erase hD⟩,
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hD).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ => rfl))
      have hs2 :
          ∑ C ∈ Finset.univ.erase Cj, (∑ v ∈ C.val, (r v : ℂ)) ^ 2 *
            ∏ C' ∈ (Finset.univ.erase Cj).erase C, (1 + ∑ v ∈ C'.val, (m v : ℂ)) =
          ∑ C ∈ cs.erase Cj.val, (∑ v ∈ C, (r v : ℂ)) ^ 2 *
            ∏ C' ∈ (cs.erase Cj.val).erase C, (1 + ∑ v ∈ C', (m v : ℂ)) :=
        Finset.sum_bij (fun C _ => C.val)
          (fun C hC => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hC).1 (Subtype.ext h), C.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun C hC => ⟨⟨C, Finset.mem_of_mem_erase hC⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hC).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
          (fun C _ => by
            congr 1
            exact Finset.prod_bij (fun C' _ => C'.val)
              (fun C' hC' => Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp hC').1 (Subtype.ext h),
                 Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hC').2).1 (Subtype.ext h), C'.2⟩⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun D hD => ⟨⟨D, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD)⟩,
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hD).1 (congrArg Subtype.val h),
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩, rfl⟩)
              (fun _ _ => rfl))
      simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero]
      have hdiff_eq :
          ↑(edgeWeight E F) *
            ((∏ C : {C : Finset V // C ∈ cs}, (1 + ∑ v ∈ C.val, (m v : ℂ))) +
              Complex.I * (∏ C ∈ Finset.univ.erase Cj, (1 + ∑ v ∈ C.val, (m v : ℂ))) +
              (∑ C : {C : Finset V // C ∈ cs}, (∑ v ∈ C.val, (r v : ℂ)) ^ 2 *
                ∏ C' ∈ Finset.univ.erase C, (1 + ∑ v ∈ C'.val, (m v : ℂ))) +
              Complex.I * (∑ C ∈ Finset.univ.erase Cj, (∑ v ∈ C.val, (r v : ℂ)) ^ 2 *
                ∏ C' ∈ (Finset.univ.erase Cj).erase C, (1 + ∑ v ∈ C'.val, (m v : ℂ)))) -
          ↑(edgeWeight E F) *
            ((∏ C : {C : Finset V // C ∈ cs}, (1 + ∑ v ∈ C.val, (m v : ℂ))) +
              Complex.I * (∏ C ∈ Finset.univ.erase Cj, (1 + ∑ v ∈ C.val, (m v : ℂ)))) =
          ↑(edgeWeight E F) * (∑ C ∈ cs, (∑ v ∈ C, (r v : ℂ)) ^ 2 *
            ∏ C' ∈ cs.erase C, (1 + ∑ v ∈ C', (m v : ℂ))) +
          ↑(edgeWeight E F) * Complex.I * (∑ C ∈ cs.erase Cj.val, (∑ v ∈ C, (r v : ℂ)) ^ 2 *
            ∏ C' ∈ (cs.erase Cj.val).erase C, (1 + ∑ v ∈ C', (m v : ℂ))) := by
        rw [hs1, hs2]; ring
      rw [hdiff_eq]
      simp [compWeight, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_prod,
        Complex.ofReal_add, Cj]; ring
    · simp [hF]
  have hcont_M (s t : ℂ) (u v : V) : Continuous (fun ε : ℝ => M_eps ε s t u v) := by
    dsimp [M_eps]; continuity
  have hle := rayleigh_of_eps_limit
    (continuous_forestMatPoly E (fun ε => M_eps ε Complex.I 0) (hcont_M _ _))
    ((continuous_forestMatPoly E (fun ε => M_eps ε Complex.I 1) (hcont_M _ _)).sub
      (continuous_forestMatPoly E (fun ε => M_eps ε Complex.I 0) (hcont_M _ _)))
    hA0 hB0 (fun ε hε t ht => by
      change A ε + B ε * t ≠ 0
      rw [hlin_eq ε t]
      refine forestMatPoly_ne_zero_of_imPosDef E hc hw (fun x hx => ?_)
      have h1 : (∑ u : V, ∑ v : V, star (x u) * Matrix.diagonal (fun v => (m v : ℂ)) u v * x v).im = 0 := by
        have : ∑ u : V, ∑ v : V, star (x u) * Matrix.diagonal (fun v => (m v : ℂ)) u v * x v =
            ∑ u : V, (m u : ℂ) * (Complex.normSq (x u) : ℂ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          calc star (x u) * (m u : ℂ) * x u = (m u : ℂ) * (x u * (starRingEnd ℂ) (x u)) := by
                change (starRingEnd ℂ) (x u) * _ * _ = _; ring
            _ = _ := by rw [Complex.mul_conj]
        rw [this, Complex.im_sum]; simp [Complex.mul_im]
      have h2 : (∑ u : V, ∑ v : V, star (x u) * ((ε * Complex.I) • (1 : Matrix V V ℂ)) u v * x v).im =
          ε * ∑ u : V, Complex.normSq (x u) := by
        have : ∑ u : V, ∑ v : V, star (x u) * ((ε * Complex.I) • (1 : Matrix V V ℂ)) u v * x v =
            (ε * Complex.I) * ∑ u : V, (Complex.normSq (x u) : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          calc star (x u) * (ε * Complex.I) * x u = (ε * Complex.I) * (x u * (starRingEnd ℂ) (x u)) := by
                change (starRingEnd ℂ) (x u) * _ * _ = _; ring
            _ = _ := by rw [Complex.mul_conj]
        rw [this, ← Complex.ofReal_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        simp [Complex.mul_re, Complex.mul_im]
      have h3 : 0 ≤ (∑ u : V, ∑ v : V, star (x u) * (Complex.I • unitRank1 j) u v * x v).im := by
        let ej : V → ℝ := fun v => if v = j then 1 else 0
        rw [show unitRank1 j = Matrix.vecMulVec (fun v => (ej v : ℂ)) (fun v => (ej v : ℂ)) by
          ext p q; dsimp [unitRank1, ej, Matrix.vecMulVec]; split_ifs <;> simp]
        rw [im_quad_smul_diag_rank1]; simp [Complex.normSq_nonneg]
      have h4 : 0 ≤ (∑ u : V, ∑ v : V, star (x u) * (t • Matrix.vecMulVec (fun v => (r v : ℂ)) (fun v => (r v : ℂ))) u v * x v).im := by
        rw [im_quad_smul_diag_rank1]; exact mul_nonneg ht (Complex.normSq_nonneg _)
      have hpos : 0 < ∑ u : V, Complex.normSq (x u) := by
        obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx
        exact lt_of_lt_of_le (Complex.normSq_pos.mpr hu₀)
          (Finset.single_le_sum (fun u _ => Complex.normSq_nonneg _) (Finset.mem_univ u₀))
      change 0 < (∑ u : V, ∑ v : V, star (x u) *
        (Matrix.diagonal (fun v => (m v : ℂ)) + (↑ε * Complex.I) • (1 : Matrix V V ℂ) +
          Complex.I • unitRank1 j + t • Matrix.vecMulVec (fun v => (r v : ℂ)) (fun v => (r v : ℂ))) u v *
        x v).im
      rw [im_quad_add, im_quad_add, im_quad_add, h1, h2]
      linarith [mul_pos hε hpos])
  dsimp [forestKNum]; linarith

lemma forestNNum_diag_pos (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (m : V → ℝ) (hm : ∀ v : V, 0 ≤ m v) (j : V) :
    0 < forestNNum E m j j := by
  have hcw (C : Finset V) : 0 ≤ compWeight m C := by
    dsimp [compWeight]; linarith [Finset.sum_nonneg (s := C) fun v _ => hm v]
  have hterm_nn (F : Finset (Fin E.length)) :
      0 ≤ @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable j j)
        (Classical.propDecidable _)
        (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j), compWeight m C) 0 := by
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => hw _ (List.get_mem E i))
        (Finset.prod_nonneg fun C _ => hcw C)
    · exact le_rfl
  have h0 : 1 ≤ @ite ℝ ((fromEdgeSet (edgeSub E ∅)).IsAcyclic ∧ (fromEdgeSet (edgeSub E ∅)).Reachable j j)
      (Classical.propDecidable _)
      (edgeWeight E ∅ * ∏ C ∈ (compSets (edgeSub E ∅)).erase (compOf (edgeSub E ∅) j), compWeight m C) 0 := by
    have he : edgeSub E ∅ = ∅ := by ext x; simp [edgeSub]
    have hac : (fromEdgeSet (∅ : Set (Sym2 V))).IsAcyclic := by rw [fromEdgeSet_empty]; exact isAcyclic_bot
    rw [he, if_pos ⟨hac, .rfl⟩]; simp only [edgeWeight, Finset.prod_empty, one_mul]
    have hprod_ge1 (S : Finset (Finset V)) : 1 ≤ ∏ C ∈ S, compWeight m C := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert C S hCS ih =>
        rw [Finset.prod_insert hCS]
        have hC1 : 1 ≤ compWeight m C := by
          dsimp [compWeight]; linarith [Finset.sum_nonneg (s := C) fun v _ => hm v]
        nlinarith
    exact hprod_ge1 _
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (h0.trans (Finset.single_le_sum (fun F _ => hterm_nn F) (Finset.mem_univ ∅)))

/-- **Lemma `lem:energy` (`hokma/Submission.tex`)**:
    for `K = -∂_{m_j} N`, `rᵀ K r ≥ ((N r)_j)²` cleared of `forestR²` denominators. -/
theorem lem_energy_attachment (E : List (WEdge V)) (hc : cleanW E)
    (hw : ∀ e ∈ E, 0 ≤ e.2.2) (m : V → ℝ) (hm : ∀ v : V, 0 ≤ m v)
    (j : V) (r : V → ℝ) :
    (∑ v : V, forestNNum E m j v * r v) ^ 2 ≤ forestKNum E m j r := by
  have hb_pos : 0 < forestNNum E m j j := forestNNum_diag_pos E hw m hm j
  set b := forestNNum E m j j
  set s := ∑ v : V, forestNNum E m j v * r v
  set α := s / b
  let r' : V → ℝ := fun v => r v - α * (if v = j then 1 else 0)
  have hnn := forestKNum_nonneg E hc hw m j r'
  have hsymm (u v : V) : forestNNum E m u v = forestNNum E m v u := by
    unfold forestNNum
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable u v
    · have h2 : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable v u :=
        ⟨h.1, h.2.symm⟩
      rw [if_pos h, if_pos h2, compOf_eq_iff.mpr h.2]
    · have h2 : ¬ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable v u) :=
        fun ⟨h1, h2'⟩ => h ⟨h1, h2'.symm⟩
      rw [if_neg h, if_neg h2]
  have hc_eq : (∑ u : V, ∑ v : V, r' u * forestNNum E m u v * r' v) =
      (∑ u : V, ∑ v : V, r u * forestNNum E m u v * r v) - s ^ 2 / b := by
    have hexp : ∀ u v : V, r' u * forestNNum E m u v * r' v =
        r u * forestNNum E m u v * r v -
        α * ((if u = j then 1 else 0) * forestNNum E m u v * r v) -
        α * (r u * forestNNum E m u v * (if v = j then 1 else 0)) +
        α ^ 2 * ((if u = j then 1 else 0) * forestNNum E m u v * (if v = j then 1 else 0)) := by
      intro u v; dsimp [r']; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ u : V, ∑ v : V, (if u = j then (1 : ℝ) else 0) * forestNNum E m u v * r v = s := by
      simp [s]
    have h2 : ∑ u : V, ∑ v : V, r u * forestNNum E m u v * (if v = j then (1 : ℝ) else 0) = s := by
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun u _ => by rw [hsymm u j]; ring
    have h3 : ∑ u : V, ∑ v : V, (if u = j then (1 : ℝ) else 0) * forestNNum E m u v * (if v = j then (1 : ℝ) else 0) = b := by
      simp [b]
    rw [h1, h2, h3]; dsimp [α]; field_simp [hb_pos.ne']; ring
  have hd_eq :
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ v ∈ C, r' v) ^ 2 *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) =
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ v ∈ C, r v) ^ 2 *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) := by
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs
    · congr 1; refine Finset.sum_congr rfl fun C hC => ?_
      have hj_nC : j ∉ C := fun hj =>
        (Finset.mem_erase.mp hC).1 (by
          have hdisj := compSets_pairwise_disjoint (edgeSub E F)
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj (Finset.mem_of_mem_erase hC)
            (compSets_mem_iff.mpr ⟨j, rfl⟩ : compOf (edgeSub E F) j ∈ compSets (edgeSub E F)) hne)
            hj (self_mem_compOf _ j))
      congr 2; refine Finset.sum_congr rfl fun v hv => by
        simp [r', show v ≠ j from fun h => hj_nC (h ▸ hv)]
    · rfl
  unfold forestKNum at hnn ⊢
  dsimp only at hnn ⊢
  rw [hc_eq, hd_eq] at hnn
  have hcb : b * (s ^ 2 / b) = s ^ 2 := mul_div_cancel₀ _ hb_pos.ne'
  linarith

end EnergyLemma

end ForestStability
