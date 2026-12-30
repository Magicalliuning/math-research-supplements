import StablePoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Real stability of the rooted-forest Laplacian determinant

Proves:
1. `det_lapMatrix_ne_zero`: `det (diag z + L_G) ≠ 0` whenever `Im(z v) > 0`
   for every vertex and every edge weight is nonnegative.
2. `det_lapMatrix_cons`: deletion-contraction for a single weighted edge via
   a unit-determinant row/column transvection.
3. `rootedList` is real stable (`IsStable (rootedList E)`) and its evaluation
   equals `det (lapMatrix E z)`.

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

abbrev WEdge (V : Type*) := V × V × ℝ

section Laplacian
variable {V : Type*} [Fintype V] [DecidableEq V]

def diffVec (u v : V) (i : V) : ℂ :=
  (if i = u then 1 else 0) - (if i = v then 1 else 0)

def edgeMat (e : WEdge V) : Matrix V V ℂ :=
  Matrix.of fun i j => (e.2.2 : ℂ) * diffVec e.1 e.2.1 i * diffVec e.1 e.2.1 j

def lapMatrix : List (WEdge V) → (V → ℂ) → Matrix V V ℂ
  | [], z => Matrix.diagonal z
  | e :: E, z => lapMatrix E z + edgeMat e

private lemma star_quad_edge (e : WEdge V) (x : V → ℂ) :
    ∑ i : V, star (x i) * ((edgeMat e).mulVec x i) =
      (e.2.2 : ℂ) * (Complex.normSq (x e.1 - x e.2.1) : ℂ) := by
  have hdiff : ∑ j : V, diffVec e.1 e.2.1 j * x j = x e.1 - x e.2.1 := by
    simp [diffVec, sub_mul, Finset.sum_sub_distrib]
  have hdiff_star : ∑ i : V, star (x i) * diffVec e.1 e.2.1 i = star (x e.1 - x e.2.1) := by
    simp [diffVec, mul_sub, Finset.sum_sub_distrib]
  have hrow (i : V) :
      (edgeMat e).mulVec x i = (e.2.2 : ℂ) * diffVec e.1 e.2.1 i * (x e.1 - x e.2.1) := by
    rw [Matrix.mulVec, dotProduct, ← hdiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [edgeMat]; ring
  calc ∑ i : V, star (x i) * ((edgeMat e).mulVec x i)
      = ∑ i : V, (star (x i) * diffVec e.1 e.2.1 i) * ((e.2.2 : ℂ) * (x e.1 - x e.2.1)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrow i]; ring
    _ = (∑ i : V, star (x i) * diffVec e.1 e.2.1 i) * ((e.2.2 : ℂ) * (x e.1 - x e.2.1)) := by
          rw [Finset.sum_mul]
    _ = star (x e.1 - x e.2.1) * ((e.2.2 : ℂ) * (x e.1 - x e.2.1)) := by
          rw [hdiff_star]
    _ = (e.2.2 : ℂ) * (star (x e.1 - x e.2.1) * (x e.1 - x e.2.1)) := by ring
    _ = (e.2.2 : ℂ) * (Complex.normSq (x e.1 - x e.2.1) : ℂ) := by
          congr 1
          rw [show star (x e.1 - x e.2.1) = (starRingEnd ℂ) (x e.1 - x e.2.1) from rfl,
            mul_comm, Complex.mul_conj]

private lemma star_quad_im (E : List (WEdge V)) (z x : V → ℂ) :
    (∑ i : V, star (x i) * ((lapMatrix E z).mulVec x i)).im =
      ∑ i : V, (z i).im * Complex.normSq (x i) := by
  induction E with
  | nil =>
    simp only [lapMatrix, Matrix.mulVec_diagonal]
    have h (i : V) : (star (x i) * (z i * x i)).im = (z i).im * Complex.normSq (x i) := by
      have : star (x i) * (z i * x i) = z i * (Complex.normSq (x i) : ℂ) := by
        calc star (x i) * (z i * x i)
            = z i * (x i * (starRingEnd ℂ) (x i)) := by
                change (starRingEnd ℂ) (x i) * (z i * x i) = _; ring
          _ = z i * (Complex.normSq (x i) : ℂ) := by rw [Complex.mul_conj]
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun i _ => h i
  | cons e E ih =>
    have hsplit :
        ∑ i : V, star (x i) * ((lapMatrix (e :: E) z).mulVec x i) =
        ∑ i : V, star (x i) * ((lapMatrix E z).mulVec x i) +
        ∑ i : V, star (x i) * ((edgeMat e).mulVec x i) := by
      simp [lapMatrix, Matrix.add_mulVec, mul_add, Finset.sum_add_distrib]
    rw [hsplit, Complex.add_im, ih, star_quad_edge]
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

theorem det_lapMatrix_ne_zero (E : List (WEdge V)) {z : V → ℂ} (hz : ∀ v, 0 < (z v).im) :
    (lapMatrix E z).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hxne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have him : ∑ i : V, (z i).im * Complex.normSq (x i) = 0 := by
    rw [← star_quad_im E z x, hx0]
    simp
  have hterm_nonneg (i : V) : 0 ≤ (z i).im * Complex.normSq (x i) :=
    mul_nonneg (hz i).le (Complex.normSq_nonneg _)
  have hzero (i : V) : (z i).im * Complex.normSq (x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nonneg j)).mp him i (Finset.mem_univ i)
  apply hxne
  funext i
  have hns : Complex.normSq (x i) = 0 :=
    (mul_eq_zero.mp (hzero i)).resolve_left (hz i).ne'
  exact Complex.normSq_eq_zero.mp hns

omit [Fintype V] in
private lemma edgeMat_loop (u : V) (w : ℝ) : edgeMat (u, u, w) = 0 := by
  ext i j
  simp [edgeMat, diffVec]

omit [Fintype V] in
theorem lapMatrix_loop (u : V) (w : ℝ) (E : List (WEdge V)) (z : V → ℂ) :
    lapMatrix ((u, u, w) :: E) z = lapMatrix E z := by
  simp [lapMatrix, edgeMat_loop]

def contractVert (u v : V) (huv : u ≠ v) (x : V) : {y : V // y ≠ u} :=
  if h : x = u then ⟨v, huv.symm⟩ else ⟨x, h⟩

def contractEdge (u v : V) (huv : u ≠ v) (e : WEdge V) : WEdge {y : V // y ≠ u} :=
  (contractVert u v huv e.1, contractVert u v huv e.2.1, e.2.2)

def contractZ (u v : V) (z : V → ℂ) : {y : V // y ≠ u} → ℂ :=
  fun x => if x.val = v then z u + z v else z x.val

def shear (u v : V) : Matrix V V ℂ :=
  Matrix.transvection v u 1

private lemma shear_mul_vec (u v : V) (huv : u ≠ v) (f : V → ℂ) (x : V) :
    (shear u v).mulVec f x = if x = v then f v + f u else f x := by
  simp only [shear, Matrix.transvection, Matrix.mulVec, dotProduct, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases hx : x = v
  · subst hx
    simp [add_mul, Finset.sum_add_distrib]
  · simp [hx, Ne.symm hx]

private lemma shear_diffVec (u v : V) (huv : u ≠ v) (a b : V) (x : {y : V // y ≠ u}) :
    (shear u v).mulVec (diffVec a b) x.val =
      diffVec (contractVert u v huv a) (contractVert u v huv b) x := by
  rw [shear_mul_vec u v huv]
  have hind (c : V) :
      (if x = contractVert u v huv c then (1 : ℂ) else 0) =
      if x.val = v then (if c = v ∨ c = u then 1 else 0) else (if c = x.val then 1 else 0) := by
    have hiff : (x = contractVert u v huv c) ↔ (if x.val = v then c = v ∨ c = u else c = x.val) := by
      unfold contractVert
      by_cases hc : c = u
      · subst hc; by_cases hx : x.val = v <;> simp [hx, Subtype.ext_iff, x.prop.symm]
      · by_cases hx : x.val = v <;> simp [hc, hx, Subtype.ext_iff, eq_comm]
    by_cases h1 : x = contractVert u v huv c
    · have hp := hiff.mp h1
      rw [if_pos h1]
      by_cases h2 : x.val = v
      · simp only [h2, ↓reduceIte] at hp ⊢; rw [if_pos hp]
      · simp only [h2, ↓reduceIte] at hp ⊢; rw [if_pos hp]
    · rw [if_neg h1]
      by_cases h2 : x.val = v
      · simp only [h2, ↓reduceIte] at hiff ⊢
        rw [if_neg (fun hc => h1 (hiff.mpr hc))]
      · simp only [h2, ↓reduceIte] at hiff ⊢
        rw [if_neg (fun hc => h1 (hiff.mpr hc))]
  unfold diffVec
  rw [hind a, hind b]
  by_cases hx : x.val = v
  · simp only [hx, ↓reduceIte]
    have hvu : v ≠ u := huv.symm
    by_cases hav : a = v <;> by_cases hau : a = u <;> by_cases hbv : b = v <;> by_cases hbu : b = u
    all_goals simp_all [eq_comm]
  · simp only [hx, ↓reduceIte]
    by_cases ha : a = x.val <;> by_cases hb : b = x.val <;> simp_all [eq_comm]

private lemma shear_conj_edge (u v : V) (huv : u ≠ v) (e : WEdge V) :
    (shear u v * edgeMat e * (shear u v).transpose).submatrix Subtype.val Subtype.val =
      edgeMat (contractEdge u v huv e) := by
  ext x y
  have hmul :
      (shear u v * edgeMat e * (shear u v).transpose) x.val y.val =
      (e.2.2 : ℂ) * (shear u v).mulVec (diffVec e.1 e.2.1) x.val *
        (shear u v).mulVec (diffVec e.1 e.2.1) y.val := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeMat, Matrix.of_apply,
      Matrix.mulVec, dotProduct]
    calc ∑ k : V, (∑ l : V, shear u v x.val l * ((e.2.2 : ℂ) * diffVec e.1 e.2.1 l * diffVec e.1 e.2.1 k)) * shear u v y.val k
        = ∑ k : V, ((e.2.2 : ℂ) * (∑ l : V, shear u v x.val l * diffVec e.1 e.2.1 l)) * (shear u v y.val k * diffVec e.1 e.2.1 k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = (e.2.2 : ℂ) * (∑ l : V, shear u v x.val l * diffVec e.1 e.2.1 l) *
            (∑ k : V, shear u v y.val k * diffVec e.1 e.2.1 k) := by
            rw [← Finset.mul_sum]
  change (shear u v * edgeMat e * (shear u v).transpose) x.val y.val = _
  rw [hmul, shear_diffVec u v huv e.1 e.2.1 x, shear_diffVec u v huv e.1 e.2.1 y]
  rfl

private lemma shear_conj_diag (u v : V) (huv : u ≠ v) (z : V → ℂ) :
    (shear u v * Matrix.diagonal z * (shear u v).transpose).submatrix Subtype.val Subtype.val =
      Matrix.diagonal (contractZ u v z) := by
  ext x y
  change (shear u v * Matrix.diagonal z * (shear u v).transpose) x.val y.val = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, shear,
    Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hxu : x.val ≠ u := x.prop
  have hyu : y.val ≠ u := y.prop
  have hterm (k : V) :
      ((if x.val = k then (1 : ℂ) else 0) + (if v = x.val ∧ u = k then 1 else 0)) * z k *
      ((if y.val = k then (1 : ℂ) else 0) + (if v = y.val ∧ u = k then 1 else 0)) =
      (if k = x.val then z x.val * ((if y.val = x.val then 1 else 0) + (if v = y.val ∧ u = x.val then 1 else 0)) else 0) +
      (if v = x.val ∧ k = u then z u * ((if y.val = u then 1 else 0) + (if v = y.val then 1 else 0)) else 0) := by
    by_cases hkx : k = x.val
    · subst hkx
      by_cases hxv : v = x.val
      · have hku : u ≠ x.val := hxu.symm
        by_cases hyv : v = y.val
        · have hyx : y.val = x.val := hyv.symm.trans hxv
          simp [hxv, hku, hyx, hyv, hxu]
        · have hyx : y.val ≠ x.val := fun eq => hyv (hxv.trans eq.symm)
          simp [hxv, hku, hyx, hyv, hxu]
      · simp [hxv, hxu.symm]
    · by_cases hku : k = u
      · subst hku
        by_cases hxv : v = x.val
        · simp [hxv, hxu, hxu.symm, hyu.symm, eq_comm]
        · simp [hxv, hxu, hxu.symm, hyu.symm, eq_comm]
      · simp [hkx, hku, Ne.symm hkx, Ne.symm hku]
  calc ∑ k : V, ((if x.val = k then (1 : ℂ) else 0) + (if v = x.val ∧ u = k then 1 else 0)) * z k *
          ((if y.val = k then (1 : ℂ) else 0) + (if v = y.val ∧ u = k then 1 else 0))
      = (∑ k : V, if k = x.val then z x.val * ((if y.val = x.val then 1 else 0) + (if v = y.val ∧ u = x.val then 1 else 0)) else 0) +
        (∑ k : V, if v = x.val ∧ k = u then z u * ((if y.val = u then 1 else 0) + (if v = y.val then 1 else 0)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => hterm k
    _ = (Matrix.diagonal (contractZ u v z)) x y := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hxu.symm, and_false,
            Matrix.diagonal_apply, contractZ]
          by_cases hxv : v = x.val
          · simp only [hxv, ↓reduceIte, true_and, Finset.sum_ite_eq', Finset.mem_univ, hyu,
              hyu.symm, add_zero]
            by_cases hxy : x = y
            · subst hxy; simp [add_comm]
            · have hne : y.val ≠ x.val := fun eq => hxy (Subtype.ext eq.symm)
              have hne2 : x.val ≠ y.val := Ne.symm hne
              simp [hxy, hne, hne2]
          · simp only [hxv, ↓reduceIte, false_and, Finset.sum_const_zero, add_zero]
            have hxv' : x.val ≠ v := Ne.symm hxv
            by_cases hxy : x = y
            · subst hxy; simp [hxv']
            · have hne : y.val ≠ x.val := fun eq => hxy (Subtype.ext eq.symm)
              simp [hxy, hne]

private lemma shear_conj_lap (u v : V) (huv : u ≠ v) (E : List (WEdge V)) (z : V → ℂ) :
    (shear u v * lapMatrix E z * (shear u v).transpose).submatrix Subtype.val Subtype.val =
      lapMatrix (E.map (contractEdge u v huv)) (contractZ u v z) := by
  induction E with
  | nil => exact shear_conj_diag u v huv z
  | cons e E ih =>
    let valF : {y : V // y ≠ u} → V := Subtype.val
    have hsplit :
        (shear u v * (lapMatrix E z + edgeMat e) * (shear u v).transpose).submatrix valF valF =
        (shear u v * lapMatrix E z * (shear u v).transpose).submatrix valF valF +
        (shear u v * edgeMat e * (shear u v).transpose).submatrix valF valF := by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
    simp only [lapMatrix, List.map_cons]
    rw [hsplit, ih, shear_conj_edge]

private lemma det_add_single_diag (M : Matrix V V ℂ) (u : V) (w : ℂ) :
    (M + Matrix.single u u w).det = M.det + w * (M.submatrix (fun x : {y : V // y ≠ u} => x.val) (fun x => x.val)).det := by
  have hrow : M + Matrix.single u u w = M.updateRow u (M u + Pi.single u w) := by
    ext i j
    by_cases hi : i = u
    · subst hi; simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [hi, Ne.symm hi, Matrix.single_apply]
  rw [hrow, Matrix.det_updateRow_add]
  congr 1
  have hupd_eq : M.updateRow u (M u) = M := by
    ext i j; by_cases hi : i = u <;> simp [hi]
  rw [hupd_eq]
  rw [show Pi.single u w = w • (Pi.single u (1 : ℂ)) by ext j; simp [Pi.single_apply]]
  rw [Matrix.det_updateRow_smul]
  congr 1
  let N := M.updateRow u (Pi.single u (1 : ℂ))
  have hdetN : N.det = ∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : ℂ) * ∏ i : V, N (σ i) i :=
    Matrix.det_apply' N
  have hdetS :
      (M.submatrix (fun x : {y : V // y ≠ u} => x.val) (fun x => x.val)).det =
      ∑ τ : Equiv.Perm {y : V // y ≠ u}, (Equiv.Perm.sign τ : ℂ) *
        ∏ x : {y : V // y ≠ u}, M (τ x).val x.val :=
    Matrix.det_apply' _
  rw [hdetN, hdetS]
  have hfilt :
      ∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : ℂ) * ∏ i : V, N (σ i) i =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V => σ u = u),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : V, N (σ i) i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ => ?_
    have hne : σ u ≠ u := by simpa using hσ
    have hprod0 : ∏ i : V, N (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ u)) (by
        have hiu : σ⁻¹ u ≠ u := by
          intro eq
          have h1 : σ (σ⁻¹ u) = σ u := congrArg σ eq
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
          exact hne h1.symm
        change N (σ (σ⁻¹ u)) (σ⁻¹ u) = 0
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        simp only [N, Matrix.updateRow_self, Pi.single_apply]
        exact if_neg (by intro eq; exact hiu (by rw [Equiv.Perm.inv_def]; exact eq)))
    simp [hprod0]
  rw [hfilt]
  let mkTau (σ : Equiv.Perm V) (hfix : σ u = u) : Equiv.Perm {y : V // y ≠ u} :=
    { toFun := fun x => ⟨σ x.val, fun eq => x.prop (σ.injective (eq.trans hfix.symm))⟩
      invFun := fun x => ⟨σ⁻¹ x.val, fun eq => x.prop (by
        have := congrArg σ eq
        simpa [hfix] using this)⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val) }
  refine Finset.sum_bij (fun (σ : Equiv.Perm V) (hσ : σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V => σ u = u)) =>
      mkTau σ (Finset.mem_filter.mp hσ).2)
    (fun _ _ => Finset.mem_univ _)
    (fun σ₁ h₁ σ₂ h₂ heq => by
      ext i
      by_cases hi : i = u
      · subst hi; exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      · exact congrArg Subtype.val (Equiv.congr_fun heq ⟨i, hi⟩))
    (fun τ _ => by
      let σ : Equiv.Perm V :=
        { toFun := fun i => if hi : i = u then u else (τ ⟨i, hi⟩).val
          invFun := fun i => if hi : i = u then u else (τ⁻¹ ⟨i, hi⟩).val
          left_inv := fun i => by
            by_cases hi : i = u
            · simp [hi]
            · simp only [hi, ↓reduceDIte, (τ ⟨i, hi⟩).prop]
              exact congrArg Subtype.val (τ.symm_apply_apply ⟨i, hi⟩)
          right_inv := fun i => by
            by_cases hi : i = u
            · simp [hi]
            · simp only [hi, ↓reduceDIte, (τ⁻¹ ⟨i, hi⟩).prop]
              exact congrArg Subtype.val (τ.apply_symm_apply ⟨i, hi⟩) }
      refine ⟨σ, by simp [σ], ?_⟩
      ext x
      simp [mkTau, σ, x.prop])
    (fun σ hσ => by
      have hfix : σ u = u := (Finset.mem_filter.mp hσ).2
      let τ : Equiv.Perm {y : V // y ≠ u} := mkTau σ hfix
      have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
        let e : V ≃ {y : V // y ≠ u} ⊕ Unit :=
          { toFun := fun i => if hi : i = u then Sum.inr () else Sum.inl ⟨i, hi⟩
            invFun := fun s => match s with | Sum.inl x => x.val | Sum.inr () => u
            left_inv := fun i => by by_cases hi : i = u <;> simp [hi]
            right_inv := fun s => by cases s with | inl x => simp [x.prop] | inr _ => simp }
        have hconj : e.permCongr σ = Equiv.Perm.sumCongr τ (Equiv.refl Unit) := by
          ext s
          cases s with
          | inl x =>
            change e (σ x.val) = Sum.inl (τ x)
            have hne : σ x.val ≠ u := fun eq => x.prop (σ.injective (eq.trans hfix.symm))
            simp [e, τ, mkTau, hne]
          | inr _ =>
            change e (σ u) = Sum.inr ()
            simp [e, hfix]
        rw [← Equiv.Perm.sign_permCongr e σ, hconj, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one]
      have hprod : ∏ i : V, N (σ i) i = ∏ x : {y : V // y ≠ u}, M (τ x).val x.val := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
        have hu1 : N (σ u) u = 1 := by simp [N, hfix]
        rw [hu1, one_mul]
        refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.val, Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by
            have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
            have hsiu : σ i ≠ u := fun eq => hiu (σ.injective (eq.trans hfix.symm))
            simp [N, τ, mkTau, hsiu])
      rw [hsign, hprod])

theorem det_lapMatrix_cons (u v : V) (huv : u ≠ v) (w : ℝ) (E : List (WEdge V)) (z : V → ℂ) :
    (lapMatrix ((u, v, w) :: E) z).det =
      (lapMatrix E z).det +
      (w : ℂ) * (lapMatrix (E.map (contractEdge u v huv)) (contractZ u v z)).det := by
  have hSdet : (shear u v).det = 1 := Matrix.det_transvection_of_ne v u huv.symm 1
  have hSTdet : (shear u v).transpose.det = 1 := by rw [Matrix.det_transpose, hSdet]
  have hconj_det (M : Matrix V V ℂ) : (shear u v * M * (shear u v).transpose).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hSdet, hSTdet, one_mul, mul_one]
  have hshear_edge :
      shear u v * edgeMat (u, v, w) * (shear u v).transpose = Matrix.single u u (w : ℂ) := by
    ext i j
    have hmul :
        (shear u v * edgeMat (u, v, w) * (shear u v).transpose) i j =
        (w : ℂ) * (shear u v).mulVec (diffVec u v) i * (shear u v).mulVec (diffVec u v) j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeMat, Matrix.of_apply,
        Matrix.mulVec, dotProduct]
      calc ∑ k : V, (∑ l : V, shear u v i l * ((w : ℂ) * diffVec u v l * diffVec u v k)) * shear u v j k
          = ∑ k : V, ((w : ℂ) * (∑ l : V, shear u v i l * diffVec u v l)) * (shear u v j k * diffVec u v k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = (w : ℂ) * (∑ l : V, shear u v i l * diffVec u v l) *
              (∑ k : V, shear u v j k * diffVec u v k) := by
              rw [← Finset.mul_sum]
    have hd (x : V) : (shear u v).mulVec (diffVec u v) x = if x = u then 1 else 0 := by
      rw [shear_mul_vec u v huv]
      by_cases hxv : x = v <;> by_cases hxu : x = u <;> simp_all [diffVec]
    rw [hmul, hd i, hd j, Matrix.single_apply]
    by_cases hi : i = u <;> by_cases hj : j = u <;> simp [hi, hj, Ne.symm]
  rw [← hconj_det (lapMatrix ((u, v, w) :: E) z)]
  have hadd :
      shear u v * lapMatrix ((u, v, w) :: E) z * (shear u v).transpose =
      shear u v * lapMatrix E z * (shear u v).transpose + Matrix.single u u (w : ℂ) := by
    simp only [lapMatrix, mul_add, add_mul, hshear_edge]
  rw [hadd, det_add_single_diag, hconj_det, shear_conj_lap u v huv E z]

end Laplacian

section RootedPoly

/-- Pull back a multiaffine polynomial from `V \ {u}` to `V` via `z_v ↦ z_u + z_v`. -/
def contractPull {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (huv : u ≠ v) (Q : MPoly {y : V // y ≠ u}) : MPoly V :=
  fun S =>
    if u ∈ S then
      if v ∈ S then 0
      else Q ((S.erase u |> insert v).subtype (fun x => x ≠ u))
    else Q (S.subtype (fun x => x ≠ u))

lemma eval_contractPull {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (huv : u ≠ v) (Q : MPoly {y : V // y ≠ u}) (z : V → ℂ) :
    eval (contractPull u v huv Q) z = eval Q (contractZ u v z) := by
  let W := {y : V // y ≠ u}
  let vW : W := ⟨v, huv.symm⟩
  -- Expand eval Q (contractZ u v z) by splitting each T : Finset W on whether vW ∈ T
  unfold eval
  have hterm (T : Finset W) :
      (Q T : ℂ) * ∏ x ∈ T, contractZ u v z x =
        if vW ∈ T then
          (Q T : ℂ) * (z u * ∏ x ∈ T.erase vW, z x.val) +
          (Q T : ℂ) * (z v * ∏ x ∈ T.erase vW, z x.val)
        else
          (Q T : ℂ) * ∏ x ∈ T, z x.val := by
    by_cases hv : vW ∈ T
    · simp only [hv, ↓reduceIte]
      rw [← Finset.mul_prod_erase T _ hv]
      have hz1 : contractZ u v z vW = z u + z v := by simp [contractZ, vW]
      have hz2 : ∏ x ∈ T.erase vW, contractZ u v z x = ∏ x ∈ T.erase vW, z x.val := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxv : x.val ≠ v := fun eq => (Finset.mem_erase.mp hx).1 (Subtype.ext eq)
        simp [contractZ, hxv]
      rw [hz1, hz2]; ring
    · simp only [hv, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxv : x.val ≠ v := fun eq => hv ((Subtype.ext eq : x = vW) ▸ hx)
      simp [contractZ, hxv]
  -- Split LHS into (u ∉ S), (u ∈ S ∧ v ∉ S), (u ∈ S ∧ v ∈ S)
  let s0 := Finset.univ.filter (fun S : Finset V => u ∉ S)
  let s1 := Finset.univ.filter (fun S : Finset V => u ∈ S ∧ v ∉ S)
  have hlhs :
      ∑ S : Finset V, (contractPull u v huv Q S : ℂ) * ∏ x ∈ S, z x =
      (∑ S ∈ s0, (Q (S.subtype (fun x => x ≠ u)) : ℂ) * ∏ x ∈ S, z x) +
      (∑ S ∈ s1, (Q ((insert v (S.erase u)).subtype (fun x => x ≠ u)) : ℂ) * ∏ x ∈ S, z x) := by
    have hsplit1 :
        ∑ S : Finset V, (contractPull u v huv Q S : ℂ) * ∏ x ∈ S, z x =
        (∑ S ∈ s0, (contractPull u v huv Q S : ℂ) * ∏ x ∈ S, z x) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset V => u ∈ S), (contractPull u v huv Q S : ℂ) * ∏ x ∈ S, z x) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset V => u ∈ S) _).symm.trans (add_comm _ _)
    rw [hsplit1]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => by simp [contractPull, (Finset.mem_filter.mp hS).2]
    · have hsub :
          ∑ S ∈ Finset.univ.filter (fun S : Finset V => u ∈ S), (contractPull u v huv Q S : ℂ) * ∏ x ∈ S, z x =
          ∑ S ∈ s1, (contractPull u v huv Q S : ℂ) * ∏ x ∈ S, z x := by
        symm
        refine Finset.sum_subset (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1⟩)
          fun S hS1 hS2 => ?_
        have hu : u ∈ S := (Finset.mem_filter.mp hS1).2
        have hv : v ∈ S := by
          by_contra hv
          exact hS2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩)
        simp [contractPull, hu, hv]
      rw [hsub]
      refine Finset.sum_congr rfl fun S hS => by
        obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hS).2
        simp [contractPull, hu, hv]
  have h0 :
      ∑ S ∈ s0, (Q (S.subtype (fun x => x ≠ u)) : ℂ) * ∏ x ∈ S, z x =
      ∑ T : Finset W, (Q T : ℂ) *
        (if vW ∈ T then z v * ∏ x ∈ T.erase vW, z x.val else ∏ x ∈ T, z x.val) := by
    refine Finset.sum_bij (fun S _ => S.subtype (fun x => x ≠ u))
      (fun _ _ => Finset.mem_univ _)
      (fun S₁ h₁ S₂ h₂ heq => by
        ext x
        by_cases hx : x = u
        · subst hx; simp [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
        · have : (⟨x, hx⟩ : W) ∈ S₁.subtype (fun y => y ≠ u) ↔ (⟨x, hx⟩ : W) ∈ S₂.subtype (fun y => y ≠ u) := by
            rw [heq]
          simpa using this)
      (fun T _ => by
        refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩, by simp [s0], ?_⟩
        ext x; simp)
      (fun S hS => by
        have hprod : ∏ x ∈ S, z x = ∏ x ∈ S.subtype (fun x => x ≠ u), z x.val := by
          refine Finset.prod_bij (fun x hx => ⟨x, fun eq => (Finset.mem_filter.mp hS).2 (eq ▸ hx)⟩)
            (fun x hx => by simp [hx])
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun x hx => ⟨x.val, by simpa using hx, rfl⟩)
            (fun _ _ => rfl)
        rw [hprod]
        by_cases hv : vW ∈ S.subtype (fun x => x ≠ u)
        · simp only [hv, ↓reduceIte]; congr 2
          congr 1
          exact (Finset.mul_prod_erase _ (fun x : W => z x.val) hv).symm
        · simp only [hv, ↓reduceIte]; congr 2)
  have h1 :
      ∑ S ∈ s1, (Q ((insert v (S.erase u)).subtype (fun x => x ≠ u)) : ℂ) * ∏ x ∈ S, z x =
      ∑ T ∈ Finset.univ.filter (fun T : Finset W => vW ∈ T),
        (Q T : ℂ) * (z u * ∏ x ∈ T.erase vW, z x.val) := by
    refine Finset.sum_bij (fun S _ => (insert v (S.erase u)).subtype (fun x => x ≠ u))
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_subtype.mpr (Finset.mem_insert_self v _)⟩)
      (fun S₁ h₁ S₂ h₂ heq => by
        obtain ⟨hu1, hv1⟩ := (Finset.mem_filter.mp h₁).2
        obtain ⟨hu2, hv2⟩ := (Finset.mem_filter.mp h₂).2
        ext x
        by_cases hxu : x = u
        · subst hxu; simp [hu1, hu2]
        by_cases hxv : x = v
        · subst hxv; simp [hv1, hv2]
        have : (⟨x, hxu⟩ : W) ∈ (insert v (S₁.erase u)).subtype (fun y => y ≠ u) ↔
               (⟨x, hxu⟩ : W) ∈ (insert v (S₂.erase u)).subtype (fun y => y ≠ u) := by
          rw [heq]
        simpa [hxv, hxu] using this)
      (fun T hT => by
        have hvT : vW ∈ T := (Finset.mem_filter.mp hT).2
        let S : Finset V := insert u ((T.erase vW).map ⟨Subtype.val, Subtype.val_injective⟩)
        have huS : u ∈ S := Finset.mem_insert_self _ _
        have hvS : v ∉ S := by
          simp [S, huv.symm, vW]
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, hvS⟩, ?_⟩
        ext x
        by_cases hxv : x = vW
        · subst hxv; simp [vW, hvT]
        · have hxvv : x.val ≠ v := fun eq => hxv (Subtype.ext eq)
          simp [S, vW, hxvv])
      (fun S hS => by
        obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp hS).2
        congr 1
        rw [← Finset.mul_prod_erase S z hu]
        congr 1
        refine Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun x hx => by
            have hxv : x ≠ v := fun eq => hv (eq ▸ (Finset.mem_erase.mp hx).2)
            exact Finset.mem_erase.mpr ⟨fun eq => hxv (congrArg Subtype.val eq),
              Finset.mem_subtype.mpr (Finset.mem_insert_of_mem hx)⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x hx => by
            have hxv : x.val ≠ v := fun eq => (Finset.mem_erase.mp hx).1 (Subtype.ext eq)
            have hmem : x.val ∈ S.erase u :=
              (Finset.mem_insert.mp (Finset.mem_subtype.mp (Finset.mem_erase.mp hx).2)).resolve_left hxv
            exact ⟨x.val, hmem, rfl⟩)
          (fun _ _ => rfl))
  rw [hlhs, h0, h1]
  rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hterm T]
  by_cases hv : vW ∈ T <;> simp [hv] <;> ring

/-- Exact multiaffine polynomial equal to `det (lapMatrix E z)`. -/
noncomputable def rootedList : ∀ {V : Type*} [Fintype V] [DecidableEq V],
    List (WEdge V) → MPoly V
  | _, _, _, [] => fun S => if S = Finset.univ then 1 else 0
  | _, _, _, (u, v, w) :: E =>
    if huv : u = v then rootedList E
    else fun S => rootedList E S + w * contractPull u v huv (rootedList (E.map (contractEdge u v huv))) S
termination_by _ _ _ E => E.length

theorem eval_rootedList {V : Type*} [Fintype V] [DecidableEq V]
    (E : List (WEdge V)) (z : V → ℂ) :
    eval (rootedList E) z = (lapMatrix E z).det := by
  generalize hn : E.length = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    cases E with
    | nil =>
      rw [rootedList]
      simp only [eval, lapMatrix, Matrix.det_diagonal]
      rw [Finset.sum_eq_single Finset.univ]
      · simp
      · intro S _ hS; simp [hS]
      · simp
    | cons e E =>
      rcases e with ⟨u, v, w⟩
      have hlt : E.length < n := by simp at hn; omega
      have hlt_map (huv : u ≠ v) : (E.map (contractEdge u v huv)).length < n := by
        simpa [List.length_map] using hlt
      rw [rootedList]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceDIte, lapMatrix_loop]
        exact ih E.length hlt E z rfl
      · simp only [huv, ↓reduceDIte]
        have hlin :
            eval (fun S => rootedList E S + w * contractPull u v huv (rootedList (E.map (contractEdge u v huv))) S) z =
            eval (rootedList E) z + (w : ℂ) * eval (contractPull u v huv (rootedList (E.map (contractEdge u v huv)))) z := by
          simp [eval, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
        rw [hlin, ih E.length hlt E z rfl, eval_contractPull, det_lapMatrix_cons u v huv w E z,
          ih _ (hlt_map huv) (E.map (contractEdge u v huv)) (contractZ u v z) rfl]

theorem isStable_rootedList {V : Type*} [Fintype V] [DecidableEq V] (E : List (WEdge V)) :
    IsStable (rootedList E) := by
  intro z hz
  rw [eval_rootedList]
  exact det_lapMatrix_ne_zero E hz

end RootedPoly

end ForestStability
