import physical.Schur
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Convexity of Physical Spectral Pairs, Phase Flags, and Three-Cycle Strategy

Proves directly inside Lean 4.33.1 for the actual unrestricted two-copy quantum
cloning game set `PhysPairs s`:
1. `spectralLawPt_of_orthonormal_eigenvectors`: any finite orthonormal family of
   eigenvectors of `Mmat U V` spanning `h` gives `spectralLawPt hU hV h`.
2. `physPairs_convex`: `Convex ℝ (PhysPairs s)` via explicit direct sums of local
   unitaries and orthogonal private flags.
3. `phase_flag_mem`: `∀ x ∈ [-2, 2], (Clone2.Duality.Phase.law x, s) ∈ PhysPairs s`.
4. `cycle_law_mem`: `(cycleLawPt, s - 1) ∈ PhysPairs s` using the concrete `dA = dB = 2`
   three-cycle permutation unitaries `(0, 3, 5, 1, 4, 7, 2, 6)`.
5. `cycle_lower_bound`: for any `s > 2` with `s^3 - 2s^2 - 17s + 2 = 0`,
   `(4 + s) / 16 ≤ omega2`.
-/

noncomputable section
namespace Clone2.Physical

open Matrix Set Clone2.Duality
open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace

/-! ### Helper: spectral law from a partial orthonormal eigenfamily spanning `h` -/

theorem spectralLawPt_of_orthonormal_eigenvectors {dA dB : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB)
    (u : ι → MixSpace dA dB) (hu : Orthonormal ℂ u) (μ : ι → Pt)
    (heig : ∀ j, (Mmat U V).toEuclideanLin (u j) = ((μ j).val : ℂ) • u j)
    (hh : h ∈ Submodule.span ℂ (Set.range u)) :
    spectralLawPt hU hV h = ∑ j : ι, Finsupp.single (μ j) (‖⟪u j, h⟫_ℂ‖ ^ 2) := by
  let M := Mmat U V
  let hM := Mmat_isHermitian U V
  let W : Submodule ℂ (MixSpace dA dB) := Submodule.span ℂ (Set.range u)
  let Wp : Submodule ℂ (MixSpace dA dB) := Wᗮ
  have hM_symm : ∀ a b : MixSpace dA dB, ⟪M.toEuclideanLin a, b⟫_ℂ = ⟪a, M.toEuclideanLin b⟫_ℂ := by
    intro a b
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
  have hW_inv : ∀ w ∈ W, M.toEuclideanLin w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [heig j]; exact Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  have hWp_inv : ∀ z ∈ Wp, M.toEuclideanLin z ∈ Wp := by
    intro z hz w hw; rw [← hM_symm]; exact hz _ (hW_inv w hw)
  let T : Wp →ₗ[ℂ] Wp := M.toEuclideanLin.restrict hWp_inv
  have hT_symm : T.IsSymmetric := fun a b => hM_symm a.val b.val
  let n := Module.finrank ℂ Wp
  let bWp : OrthonormalBasis (Fin n) ℂ Wp := hT_symm.eigenvectorBasis rfl
  let lamWp : Fin n → ℝ := hT_symm.eigenvalues rfl
  have hlamWp_mem : ∀ k : Fin n, lamWp k ∈ Icc (-2 : ℝ) 2 := by
    intro k
    let vk : MixSpace dA dB := (bWp k).val
    have hvk_norm : ‖vk‖ = 1 := bWp.orthonormal.1 k
    have hvk_eig : M.toEuclideanLin vk = (lamWp k : ℂ) • vk :=
      congrArg Subtype.val (hT_symm.apply_eigenvectorBasis rfl k)
    have hbd := Mmat_bound hU hV vk
    rw [show Mmat U V = M from rfl, hvk_eig, inner_smul_right, Complex.mul_re,
        re_inner_self_eq_norm_sq, hvk_norm] at hbd
    simp only [Complex.ofReal_re, Complex.ofReal_im, one_pow, mul_one, zero_mul, sub_zero,
      abs_le] at hbd
    exact hbd
  let fAll : ι ⊕ Fin n → MixSpace dA dB
    | .inl j => u j
    | .inr k => (bWp k).val
  let μAll : ι ⊕ Fin n → Pt
    | .inl j => μ j
    | .inr k => ⟨lamWp k, hlamWp_mem k⟩
  have hf_ortho : Orthonormal ℂ fAll := by
    rw [orthonormal_iff_ite]
    rintro (j₁ | k₁) (j₂ | k₂)
    · simp only [fAll, Sum.inl.injEq]
      exact orthonormal_iff_ite.mp hu j₁ j₂
    · simp only [fAll, reduceCtorEq, ↓reduceIte]
      exact (bWp k₂).property (u j₁) (Submodule.subset_span ⟨j₁, rfl⟩)
    · simp only [fAll, reduceCtorEq, ↓reduceIte]
      rw [← inner_conj_symm, (bWp k₁).property (u j₂) (Submodule.subset_span ⟨j₂, rfl⟩), map_zero]
    · simp only [fAll, Sum.inr.injEq]
      exact orthonormal_iff_ite.mp bWp.orthonormal k₁ k₂
  let bAll : OrthonormalBasis (ι ⊕ Fin n) ℂ (MixSpace dA dB) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hf_ortho (by
      rw [eq_bot_iff]; intro x hx
      have hxWp : x ∈ Wp := by
        intro w hw
        exact hx w (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩) hw)
      have hrepr : (⟨x, hxWp⟩ : Wp) = 0 := by
        rw [← bWp.sum_repr' ⟨x, hxWp⟩]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h0 : ⟪bWp k, (⟨x, hxWp⟩ : Wp)⟫_ℂ = 0 :=
          hx (fAll (.inr k)) (Submodule.subset_span ⟨.inr k, rfl⟩)
        rw [h0, zero_smul]
      rw [Submodule.mem_bot]
      exact congrArg Subtype.val hrepr)
  have hbAll_apply : ∀ a, bAll a = fAll a := fun a => by
    simp [bAll]
  have heigAll : ∀ a, M.toEuclideanLin (bAll a) = ((μAll a).val : ℂ) • bAll a := by
    intro a; rw [hbAll_apply]
    rcases a with j | k
    · exact heig j
    · exact congrArg Subtype.val (hT_symm.apply_eigenvectorBasis rfl k)
  rw [spectralLawPt_eq_of_eigenbasis hU hV h bAll μAll heigAll, Fintype.sum_sum_type]
  have hzero : ∑ k : Fin n, Finsupp.single (μAll (.inr k)) (‖⟪bAll (.inr k), h⟫_ℂ‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [hbAll_apply]
      have : ⟪(bWp k).val, h⟫_ℂ = 0 := by
        rw [← inner_conj_symm, (bWp k).property h hh, map_zero]
      simp only [fAll, this, norm_zero, zero_pow two_ne_zero, Finsupp.single_zero]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [hbAll_apply]

/-! ### Direct-sum convexity of `PhysPairs s` -/

private def regEquiv (d₁ d₂ : ℕ) : Reg (d₁ + d₂) ≃ Reg d₁ ⊕ Reg d₂ where
  toFun | (q₁, q₂, e) => match finSumFinEquiv.symm e with
    | .inl e₁ => .inl (q₁, q₂, e₁)
    | .inr e₂ => .inr (q₁, q₂, e₂)
  invFun
    | .inl (q₁, q₂, e₁) => (q₁, q₂, finSumFinEquiv (.inl e₁))
    | .inr (q₁, q₂, e₂) => (q₁, q₂, finSumFinEquiv (.inr e₂))
  left_inv := by
    rintro ⟨q₁, q₂, e⟩
    cases h : finSumFinEquiv.symm e with
    | inl e₁ => simp [show e = finSumFinEquiv (.inl e₁) by rw [← h, Equiv.apply_symm_apply]]
    | inr e₂ => simp [show e = finSumFinEquiv (.inr e₂) by rw [← h, Equiv.apply_symm_apply]]
  right_inv := by rintro (⟨q₁, q₂, e₁⟩ | ⟨q₁, q₂, e₂⟩) <;> simp

private def dsumMat {d₁ d₂ : ℕ}
    (A : Matrix (Reg d₁) (Reg d₁) ℂ) (B : Matrix (Reg d₂) (Reg d₂) ℂ) :
    Matrix (Reg (d₁ + d₂)) (Reg (d₁ + d₂)) ℂ :=
  Matrix.reindex (regEquiv d₁ d₂).symm (regEquiv d₁ d₂).symm (Matrix.fromBlocks A 0 0 B)

private theorem dsumMat_unitary {d₁ d₂ : ℕ}
    {A : Matrix (Reg d₁) (Reg d₁) ℂ} {B : Matrix (Reg d₂) (Reg d₂) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Reg d₁) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Reg d₂) ℂ) :
    dsumMat A B ∈ Matrix.unitaryGroup (Reg (d₁ + d₂)) ℂ := by
  have hAm : Aᴴ * A = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hA; rwa [star_eq_conjTranspose] at this
  have hBm : Bᴴ * B = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hB; rwa [star_eq_conjTranspose] at this
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  unfold dsumMat
  rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, fromBlocks_conjTranspose, conjTranspose_zero,
      fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hAm, hBm, fromBlocks_one]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply]

private def flagOf {d₁ d₂ : ℕ} (e : Fin (d₁ + d₂)) : Bool :=
  match finSumFinEquiv.symm e with
  | .inl _ => false
  | .inr _ => true

private def freeFlag {dA₁ dA₂ dB₁ dB₂ : ℕ} (f : FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) : Bool × Bool :=
  (flagOf f.2.2.1, flagOf f.2.2.2)

private def idxFlag {dA₁ dA₂ dB₁ dB₂ : ℕ} (i : Idx (dA₁ + dA₂) (dB₁ + dB₂)) : Bool × Bool :=
  (flagOf i.2.1.2.2, flagOf i.2.2.2.2)

private def idxEmbL {dA₁ dA₂ dB₁ dB₂ : ℕ} : Idx dA₁ dB₁ → Idx (dA₁ + dA₂) (dB₁ + dB₂)
  | (r, (a₁, a₂, eA), (b₁, b₂, eB)) =>
    (r, (a₁, a₂, finSumFinEquiv (.inl eA)), (b₁, b₂, finSumFinEquiv (.inl eB)))

private def idxEmbR {dA₁ dA₂ dB₁ dB₂ : ℕ} : Idx dA₂ dB₂ → Idx (dA₁ + dA₂) (dB₁ + dB₂)
  | (r, (a₁, a₂, eA), (b₁, b₂, eB)) =>
    (r, (a₁, a₂, finSumFinEquiv (.inr eA)), (b₁, b₂, finSumFinEquiv (.inr eB)))

private def freeEmbL {dA₁ dA₂ dB₁ dB₂ : ℕ} : FreeIdx dA₁ dB₁ → FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)
  | (q₁, q₂, eA, eB) => (q₁, q₂, finSumFinEquiv (.inl eA), finSumFinEquiv (.inl eB))

private def freeEmbR {dA₁ dA₂ dB₁ dB₂ : ℕ} : FreeIdx dA₂ dB₂ → FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)
  | (q₁, q₂, eA, eB) => (q₁, q₂, finSumFinEquiv (.inr eA), finSumFinEquiv (.inr eB))

private theorem freeEmbL_inj {dA₁ dA₂ dB₁ dB₂ : ℕ} :
    Function.Injective (freeEmbL (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂)) := by
  rintro ⟨q1, q2, eA, eB⟩ ⟨q1', q2', eA', eB'⟩ h
  simp [freeEmbL, finSumFinEquiv.injective.eq_iff] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem freeEmbR_inj {dA₁ dA₂ dB₁ dB₂ : ℕ} :
    Function.Injective (freeEmbR (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂)) := by
  rintro ⟨q1, q2, eA, eB⟩ ⟨q1', q2', eA', eB'⟩ h
  simp [freeEmbR, finSumFinEquiv.injective.eq_iff] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem freeEmbL_ne_R {dA₁ dA₂ dB₁ dB₂ : ℕ} (a : FreeIdx dA₁ dB₁) (b : FreeIdx dA₂ dB₂) :
    freeEmbL (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂) a ≠ freeEmbR b := by
  intro h; have hf := congrArg freeFlag h
  simp [freeFlag, freeEmbL, freeEmbR, flagOf] at hf

private theorem dsumMat_zero_of_flag {d₁ d₂ : ℕ}
    (A : Matrix (Reg d₁) (Reg d₁) ℂ) (B : Matrix (Reg d₂) (Reg d₂) ℂ)
    (i j : Reg (d₁ + d₂)) (h : flagOf i.2.2 ≠ flagOf j.2.2) : dsumMat A B i j = 0 := by
  rcases i with ⟨q1, q2, e⟩; rcases j with ⟨q1', q2', e'⟩
  simp only [dsumMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, regEquiv,
    Equiv.coe_fn_mk, flagOf] at h ⊢
  cases h1 : finSumFinEquiv.symm e <;> cases h2 : finSumFinEquiv.symm e' <;> simp_all

private theorem Cmat_dsum_zero {dA₁ dA₂ dB₁ dB₂ : ℕ}
    (U₁ : Challenge → Matrix (Reg dA₁) (Reg dA₁) ℂ)
    (V₁ : Challenge → Matrix (Reg dB₁) (Reg dB₁) ℂ)
    (U₂ : Challenge → Matrix (Reg dA₂) (Reg dA₂) ℂ)
    (V₂ : Challenge → Matrix (Reg dB₂) (Reg dB₂) ℂ)
    (x : Challenge) (i : Idx (dA₁ + dA₂) (dB₁ + dB₂)) (f : FreeIdx (dA₁ + dA₂) (dB₁ + dB₂))
    (h : idxFlag i ≠ freeFlag f) :
    Cmat (fun c => dsumMat (U₁ c) (U₂ c)) (fun c => dsumMat (V₁ c) (V₂ c)) x i f = 0 := by
  rw [Cmat, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : idxFlag i = idxFlag k
  · have hkf : idxFlag k ≠ freeFlag f := hik ▸ h
    have hK : insK x k f = 0 := by
      rw [insK]; split_ifs with he
      · exfalso; apply hkf; rw [he]
        rcases k with ⟨⟨r1, r2⟩, _⟩; rcases f with ⟨q1, q2, eA, eB⟩
        unfold insEmb idxFlag freeFlag; split_ifs <;> rfl
      · rfl
    rw [hK, mul_zero]
  · have hW : (respOp (dsumMat (U₁ x) (U₂ x)) (dsumMat (V₁ x) (V₂ x)))ᴴ i k = 0 := by
      rw [respOp_conjTranspose, respOp]
      have hne : flagOf i.2.1.2.2 ≠ flagOf k.2.1.2.2 ∨ flagOf i.2.2.2.2 ≠ flagOf k.2.2.2.2 := by
        by_contra hc; push_neg at hc; exact hik (Prod.ext hc.1 hc.2)
      rcases hne with hA | hB
      · simp only [conjTranspose_apply]
        rw [dsumMat_zero_of_flag _ _ _ _ hA.symm, star_zero]; simp
      · simp only [conjTranspose_apply]
        rw [dsumMat_zero_of_flag _ _ _ _ hB.symm, star_zero]; simp
    rw [hW, zero_mul]

private theorem Cmat_dsum_emb {dA₁ dA₂ dB₁ dB₂ : ℕ}
    (U₁ : Challenge → Matrix (Reg dA₁) (Reg dA₁) ℂ)
    (V₁ : Challenge → Matrix (Reg dB₁) (Reg dB₁) ℂ)
    (U₂ : Challenge → Matrix (Reg dA₂) (Reg dA₂) ℂ)
    (V₂ : Challenge → Matrix (Reg dB₂) (Reg dB₂) ℂ)
    (x : Challenge) :
    let U := fun c => dsumMat (U₁ c) (U₂ c)
    let V := fun c => dsumMat (V₁ c) (V₂ c)
    (∀ i f, Cmat U V x (idxEmbL i) (freeEmbL f) = Cmat U₁ V₁ x i f) ∧
    (∀ i f, Cmat U V x (idxEmbR i) (freeEmbR f) = Cmat U₂ V₂ x i f) := by
  intro U V
  have hinsL : ∀ (k : Idx dA₁ dB₁) (f : FreeIdx dA₁ dB₁),
      insK (dA := dA₁ + dA₂) (dB := dB₁ + dB₂) x (idxEmbL k) (freeEmbL f) = insK x k f := fun k f => by
    rcases x with ⟨x1, x2⟩; rcases k with ⟨⟨r1, r2⟩, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩
    rcases f with ⟨q1, q2, eA', eB'⟩
    fin_cases x1 <;> fin_cases x2 <;>
      simp [insK, insEmb, idxEmbL, freeEmbL, finSumFinEquiv.injective.eq_iff]
  have hinsR : ∀ (k : Idx dA₂ dB₂) (f : FreeIdx dA₂ dB₂),
      insK (dA := dA₁ + dA₂) (dB := dB₁ + dB₂) x (idxEmbR k) (freeEmbR f) = insK x k f := fun k f => by
    rcases x with ⟨x1, x2⟩; rcases k with ⟨⟨r1, r2⟩, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩
    rcases f with ⟨q1, q2, eA', eB'⟩
    fin_cases x1 <;> fin_cases x2 <;>
      simp [insK, insEmb, idxEmbR, freeEmbR, finSumFinEquiv.injective.eq_iff]
  have hL_inj : Function.Injective (idxEmbL (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂)) := by
    rintro ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩ ⟨r', ⟨a1', a2', eA'⟩, ⟨b1', b2', eB'⟩⟩ h
    simp [idxEmbL, finSumFinEquiv.injective.eq_iff] at h
    rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl
  have hR_inj : Function.Injective (idxEmbR (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂)) := by
    rintro ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩ ⟨r', ⟨a1', a2', eA'⟩, ⟨b1', b2', eB'⟩⟩ h
    simp [idxEmbR, finSumFinEquiv.injective.eq_iff] at h
    rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl
  constructor
  · intro i f
    rw [Cmat, Cmat, Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idxEmbL))]
    · rw [Finset.sum_image (fun a _ b _ h => hL_inj h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hinsL]
      rcases i with ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩
      rcases k with ⟨s, ⟨c1, c2, ec⟩, ⟨d1, d2, fd⟩⟩
      simp [U, V, idxEmbL, respOp_conjTranspose, respOp, conjTranspose_apply, dsumMat, regEquiv]
    · intro k _ hk
      have hfl : idxFlag k ≠ (false, false) := fun hf => by
        rcases k with ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩
        simp only [idxFlag, flagOf, Prod.mk.injEq] at hf
        cases hA : finSumFinEquiv.symm eA with
        | inl eA₁ =>
          cases hB : finSumFinEquiv.symm eB with
          | inl eB₁ =>
            exact hk (Finset.mem_image.mpr ⟨(r, (a1, a2, eA₁), (b1, b2, eB₁)), Finset.mem_univ _,
              by simp [idxEmbL, ← hA, ← hB]⟩)
          | inr _ => simp [hB] at hf
        | inr _ => simp [hA] at hf
      have hK : insK x k (freeEmbL f) = 0 := by
        rw [insK]; split_ifs with he
        · exfalso; apply hfl; rw [he]
          rcases k with ⟨⟨r1, r2⟩, _⟩; rcases f with ⟨q1, q2, eA', eB'⟩
          unfold insEmb idxFlag freeEmbL flagOf; split_ifs <;> simp
        · rfl
      rw [hK, mul_zero]
  · intro i f
    rw [Cmat, Cmat, Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idxEmbR))]
    · rw [Finset.sum_image (fun a _ b _ h => hR_inj h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hinsR]
      rcases i with ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩
      rcases k with ⟨s, ⟨c1, c2, ec⟩, ⟨d1, d2, fd⟩⟩
      simp [U, V, idxEmbR, respOp_conjTranspose, respOp, conjTranspose_apply, dsumMat, regEquiv]
    · intro k _ hk
      have hfl : idxFlag k ≠ (true, true) := fun hf => by
        rcases k with ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩
        simp only [idxFlag, flagOf, Prod.mk.injEq] at hf
        cases hA : finSumFinEquiv.symm eA with
        | inr eA₂ =>
          cases hB : finSumFinEquiv.symm eB with
          | inr eB₂ =>
            exact hk (Finset.mem_image.mpr ⟨(r, (a1, a2, eA₂), (b1, b2, eB₂)), Finset.mem_univ _,
              by simp [idxEmbR, ← hA, ← hB]⟩)
          | inl _ => simp [hB] at hf
        | inl _ => simp [hA] at hf
      have hK : insK x k (freeEmbR f) = 0 := by
        rw [insK]; split_ifs with he
        · exfalso; apply hfl; rw [he]
          rcases k with ⟨⟨r1, r2⟩, _⟩; rcases f with ⟨q1, q2, eA', eB'⟩
          unfold insEmb idxFlag freeEmbR flagOf; split_ifs <;> simp
        · rfl
      rw [hK, mul_zero]

private theorem gram_dsum_block {dA₁ dA₂ dB₁ dB₂ : ℕ}
    (U₁ : Challenge → Matrix (Reg dA₁) (Reg dA₁) ℂ)
    (V₁ : Challenge → Matrix (Reg dB₁) (Reg dB₁) ℂ)
    (U₂ : Challenge → Matrix (Reg dA₂) (Reg dA₂) ℂ)
    (V₂ : Challenge → Matrix (Reg dB₂) (Reg dB₂) ℂ)
    (x y : Challenge) :
    let U := fun c => dsumMat (U₁ c) (U₂ c)
    let V := fun c => dsumMat (V₁ c) (V₂ c)
    (∀ f g, freeFlag f ≠ freeFlag g → ((Cmat U V x)ᴴ * Cmat U V y) f g = 0) ∧
    (∀ f g, ((Cmat U V x)ᴴ * Cmat U V y) (freeEmbL f) (freeEmbL g) =
      ((Cmat U₁ V₁ x)ᴴ * Cmat U₁ V₁ y) f g) ∧
    (∀ f g, ((Cmat U V x)ᴴ * Cmat U V y) (freeEmbR f) (freeEmbR g) =
      ((Cmat U₂ V₂ x)ᴴ * Cmat U₂ V₂ y) f g) := by
  intro U V
  have hx := Cmat_dsum_emb U₁ V₁ U₂ V₂ x
  have hy := Cmat_dsum_emb U₁ V₁ U₂ V₂ y
  refine ⟨fun f g hne => ?_, fun f g => ?_, fun f g => ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : idxFlag i = freeFlag f
    · rw [Cmat_dsum_zero _ _ _ _ y i g (h1.symm ▸ hne), mul_zero]
    · rw [conjTranspose_apply, Cmat_dsum_zero _ _ _ _ x i f h1, star_zero, zero_mul]
  · simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (idxEmbL (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂))))]
    · rw [Finset.sum_image (by
        rintro ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩ _ ⟨r', ⟨a1', a2', eA'⟩, ⟨b1', b2', eB'⟩⟩ _ h
        simp [idxEmbL, finSumFinEquiv.injective.eq_iff] at h
        rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl)]
      exact Finset.sum_congr rfl fun i _ => by rw [hx.1, hy.1]
    · intro i _ hi
      have hfl : idxFlag i ≠ (false, false) := fun hf => by
        rcases i with ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩
        simp only [idxFlag, flagOf, Prod.mk.injEq] at hf
        cases hA : finSumFinEquiv.symm eA with
        | inl eA₁ =>
          cases hB : finSumFinEquiv.symm eB with
          | inl eB₁ =>
            exact hi (Finset.mem_image.mpr ⟨(r, (a1, a2, eA₁), (b1, b2, eB₁)), Finset.mem_univ _,
              by simp [idxEmbL, ← hA, ← hB]⟩)
          | inr _ => simp [hB] at hf
        | inr _ => simp [hA] at hf
      rw [Cmat_dsum_zero _ _ _ _ x i _ (by simpa [freeFlag, freeEmbL, flagOf] using hfl),
          star_zero, zero_mul]
  · simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (idxEmbR (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂))))]
    · rw [Finset.sum_image (by
        rintro ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩ _ ⟨r', ⟨a1', a2', eA'⟩, ⟨b1', b2', eB'⟩⟩ _ h
        simp [idxEmbR, finSumFinEquiv.injective.eq_iff] at h
        rcases h with ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl)]
      exact Finset.sum_congr rfl fun i _ => by rw [hx.2, hy.2]
    · intro i _ hi
      have hfl : idxFlag i ≠ (true, true) := fun hf => by
        rcases i with ⟨r, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩
        simp only [idxFlag, flagOf, Prod.mk.injEq] at hf
        cases hA : finSumFinEquiv.symm eA with
        | inr eA₂ =>
          cases hB : finSumFinEquiv.symm eB with
          | inr eB₂ =>
            exact hi (Finset.mem_image.mpr ⟨(r, (a1, a2, eA₂), (b1, b2, eB₂)), Finset.mem_univ _,
              by simp [idxEmbR, ← hA, ← hB]⟩)
          | inl _ => simp [hB] at hf
        | inl _ => simp [hA] at hf
      rw [Cmat_dsum_zero _ _ _ _ x i _ (by simpa [freeFlag, freeEmbR, flagOf] using hfl),
          star_zero, zero_mul]

private def liftVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (v : EuclideanSpace ℂ α) : EuclideanSpace ℂ β :=
  ∑ i : α, v i • EuclideanSpace.single (e i) 1

private theorem liftVec_inner {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {e : α → β} (he : Function.Injective e) (u v : EuclideanSpace ℂ α) :
    ⟪liftVec e u, liftVec e v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [liftVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [he.eq_iff, mul_comm]
  · intro j _ hj; simp [he.eq_iff, hj, hj.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem liftVec_inner_disjoint {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    [DecidableEq β] {e₁ : α₁ → β} {e₂ : α₂ → β} (hd : ∀ a b, e₁ a ≠ e₂ b)
    (u : EuclideanSpace ℂ α₁) (v : EuclideanSpace ℂ α₂) :
    ⟪liftVec e₁ u, liftVec e₂ v⟫_ℂ = 0 := by
  simp only [liftVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.single_apply]
  exact Finset.sum_eq_zero fun j _ =>
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => by simp [hd i j, (hd i j).symm])

private theorem liftVec_apply_emb {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {e : α → β} (he : Function.Injective e) (v : EuclideanSpace ℂ α) (i : α) :
    liftVec e v (e i) = v i := by
  simp only [liftVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [he.eq_iff, hj, hj.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem liftVec_apply_not_mem {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {e : α → β} (v : EuclideanSpace ℂ α) (k : β) (hk : ∀ i, e i ≠ k) :
    liftVec e v k = 0 := by
  simp only [liftVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun i _ => by simp [hk i, (hk i).symm]

private theorem liftVec_smul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (c : ℂ) (v : EuclideanSpace ℂ α) :
    liftVec e (c • v) = c • liftVec e v := by
  simp only [liftVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

private theorem liftVec_sum {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (s : Finset γ) (f : γ → EuclideanSpace ℂ α) :
    liftVec e (∑ x ∈ s, f x) = ∑ x ∈ s, liftVec e (f x) := by
  simp only [liftVec, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

private theorem block_mul_lift {dA₁ dA₂ dB₁ dB₂ : ℕ}
    {A : Matrix (FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) (FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) ℂ}
    {A₁ : Matrix (FreeIdx dA₁ dB₁) (FreeIdx dA₁ dB₁) ℂ}
    (hzero : ∀ f g, freeFlag f ≠ freeFlag g → A f g = 0)
    (hemb : ∀ f g, A (freeEmbL f) (freeEmbL g) = A₁ f g)
    (u : EuclideanSpace ℂ (FreeIdx dA₁ dB₁)) :
    A.toEuclideanLin (liftVec freeEmbL u) = liftVec freeEmbL (A₁.toEuclideanLin u) := by
  ext f
  simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image freeEmbL))]
  · rw [Finset.sum_image (fun a _ b _ h => freeEmbL_inj h)]
    rcases f with ⟨q1, q2, eA, eB⟩
    cases hA : finSumFinEquiv.symm eA with
    | inl eA₁ =>
      cases hB : finSumFinEquiv.symm eB with
      | inl eB₁ =>
        have hfeq : (q1, q2, eA, eB) = freeEmbL (q1, q2, eA₁, eB₁) := by simp [freeEmbL, ← hA, ← hB]
        rw [hfeq, liftVec_apply_emb freeEmbL_inj]
        simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun g _ => by rw [hemb, liftVec_apply_emb freeEmbL_inj]
      | inr _ =>
        rw [liftVec_apply_not_mem _ _ (by intro a h; simp [freeEmbL] at h; rw [← h.2.2.2] at hB; simp at hB)]
        exact Finset.sum_eq_zero fun g _ => by rw [hzero _ _ (by simp [freeFlag, freeEmbL, flagOf, hB]), zero_mul]
    | inr _ =>
      rw [liftVec_apply_not_mem _ _ (by intro a h; simp [freeEmbL] at h; rw [← h.2.2.1] at hA; simp at hA)]
      exact Finset.sum_eq_zero fun g _ => by rw [hzero _ _ (by simp [freeFlag, freeEmbL, flagOf, hA]), zero_mul]
  · intro g _ hg
    rw [liftVec_apply_not_mem _ _ (fun a h => hg (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)),
        mul_zero]

private theorem block_mul_liftR {dA₁ dA₂ dB₁ dB₂ : ℕ}
    {A : Matrix (FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) (FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) ℂ}
    {A₂ : Matrix (FreeIdx dA₂ dB₂) (FreeIdx dA₂ dB₂) ℂ}
    (hzero : ∀ f g, freeFlag f ≠ freeFlag g → A f g = 0)
    (hemb : ∀ f g, A (freeEmbR f) (freeEmbR g) = A₂ f g)
    (u : EuclideanSpace ℂ (FreeIdx dA₂ dB₂)) :
    A.toEuclideanLin (liftVec freeEmbR u) = liftVec freeEmbR (A₂.toEuclideanLin u) := by
  ext f
  simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image freeEmbR))]
  · rw [Finset.sum_image (fun a _ b _ h => freeEmbR_inj h)]
    rcases f with ⟨q1, q2, eA, eB⟩
    cases hA : finSumFinEquiv.symm eA with
    | inr eA₂ =>
      cases hB : finSumFinEquiv.symm eB with
      | inr eB₂ =>
        have hfeq : (q1, q2, eA, eB) = freeEmbR (q1, q2, eA₂, eB₂) := by simp [freeEmbR, ← hA, ← hB]
        rw [hfeq, liftVec_apply_emb freeEmbR_inj]
        simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun g _ => by rw [hemb, liftVec_apply_emb freeEmbR_inj]
      | inl _ =>
        rw [liftVec_apply_not_mem _ _ (by intro a h; simp [freeEmbR] at h; rw [← h.2.2.2] at hB; simp at hB)]
        exact Finset.sum_eq_zero fun g _ => by rw [hzero _ _ (by simp [freeFlag, freeEmbR, flagOf, hB]), zero_mul]
    | inl _ =>
      rw [liftVec_apply_not_mem _ _ (by intro a h; simp [freeEmbR] at h; rw [← h.2.2.1] at hA; simp at hA)]
      exact Finset.sum_eq_zero fun g _ => by rw [hzero _ _ (by simp [freeFlag, freeEmbR, flagOf, hA]), zero_mul]
  · intro g _ hg
    rw [liftVec_apply_not_mem _ _ (fun a h => hg (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)),
        mul_zero]

private theorem fromBlocks_mul_lift {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {e : α → β}
    (M₁₁ M₁₂ M₂₁ M₂₂ : Matrix β β ℂ) (N₁₁ N₁₂ N₂₁ N₂₂ : Matrix α α ℂ)
    (h11 : ∀ u, M₁₁.toEuclideanLin (liftVec e u) = liftVec e (N₁₁.toEuclideanLin u))
    (h12 : ∀ u, M₁₂.toEuclideanLin (liftVec e u) = liftVec e (N₁₂.toEuclideanLin u))
    (h21 : ∀ u, M₂₁.toEuclideanLin (liftVec e u) = liftVec e (N₂₁.toEuclideanLin u))
    (h22 : ∀ u, M₂₂.toEuclideanLin (liftVec e u) = liftVec e (N₂₂.toEuclideanLin u))
    (v : EuclideanSpace ℂ (α ⊕ α)) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin (liftVec (Sum.map e e) v) =
      liftVec (Sum.map e e) ((Matrix.fromBlocks N₁₁ N₁₂ N₂₁ N₂₂).toEuclideanLin v) := by
  let v1 : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i => v (.inl i))
  let v2 : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i => v (.inr i))
  have hlhs : ∀ (g : β ⊕ β),
      liftVec (Sum.map e e) v g =
        match g with | .inl b => liftVec e v1 b | .inr b => liftVec e v2 b := by
    rintro (b | b) <;>
      simp [liftVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        Fintype.sum_sum_type, Sum.map_inl, Sum.map_inr, EuclideanSpace.single_apply,
        Pi.single_apply, v1, v2]
  have hrhs : ∀ (w : EuclideanSpace ℂ (α ⊕ α)) (g : β ⊕ β),
      liftVec (Sum.map e e) w g =
        match g with
        | .inl b => liftVec e (WithLp.toLp 2 (fun i => w (.inl i))) b
        | .inr b => liftVec e (WithLp.toLp 2 (fun i => w (.inr i))) b := by
    intro w g; rcases g with b | b <;>
      simp [liftVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        Fintype.sum_sum_type, Sum.map_inl, Sum.map_inr, EuclideanSpace.single_apply,
        Pi.single_apply]
  ext (b | b)
  · have h1 := congrArg (fun z : EuclideanSpace ℂ β => z b) (h11 v1)
    have h2 := congrArg (fun z : EuclideanSpace ℂ β => z b) (h12 v2)
    rw [hrhs]
    have hblock : ∀ i : α,
        ((Matrix.fromBlocks N₁₁ N₁₂ N₂₁ N₂₂).toEuclideanLin v) (.inl i) =
          (N₁₁.toEuclideanLin v1) i + (N₁₂.toEuclideanLin v2) i := fun i => by
      simp [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, v1, v2]
    change (∑ x : β ⊕ β, Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (.inl b) x * liftVec (Sum.map e e) v x) = _
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, hlhs]
    change (M₁₁.toEuclideanLin (liftVec e v1)) b + (M₁₂.toEuclideanLin (liftVec e v2)) b = _
    rw [h1, h2]
    simp only [liftVec, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hblock, add_mul, Finset.sum_add_distrib]
  · have h1 := congrArg (fun z : EuclideanSpace ℂ β => z b) (h21 v1)
    have h2 := congrArg (fun z : EuclideanSpace ℂ β => z b) (h22 v2)
    rw [hrhs]
    have hblock : ∀ i : α,
        ((Matrix.fromBlocks N₁₁ N₁₂ N₂₁ N₂₂).toEuclideanLin v) (.inr i) =
          (N₂₁.toEuclideanLin v1) i + (N₂₂.toEuclideanLin v2) i := fun i => by
      simp [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, v1, v2]
    change (∑ x : β ⊕ β, Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ (.inr b) x * liftVec (Sum.map e e) v x) = _
    rw [Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hlhs]
    change (M₂₁.toEuclideanLin (liftVec e v1)) b + (M₂₂.toEuclideanLin (liftVec e v2)) b = _
    rw [h1, h2]
    simp only [liftVec, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hblock, add_mul, Finset.sum_add_distrib]

set_option maxHeartbeats 800000 in
/-- Direct-sum convexity of the physical spectral-pair set `PhysPairs s`. -/
theorem physPairs_convex (s : ℝ) : Convex ℝ (PhysPairs s) := by
  rintro z₁ ⟨dA₁, dB₁, hdA₁, hdB₁, U₁, V₁, hU₁, hV₁, v₁, hv₁, hz₁_1, hz₁_2⟩
  rintro z₂ ⟨dA₂, dB₂, hdA₂, hdB₂, U₂, V₂, hU₂, hV₂, v₂, hv₂, hz₂_1, hz₂_2⟩
  intro α β hα hβ hαβ
  let U := fun x => dsumMat (U₁ x) (U₂ x)
  let V := fun x => dsumMat (V₁ x) (V₂ x)
  have hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg (dA₁ + dA₂)) ℂ :=
    fun x => dsumMat_unitary (hU₁ x) (hU₂ x)
  have hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg (dB₁ + dB₂)) ℂ :=
    fun x => dsumMat_unitary (hV₁ x) (hV₂ x)
  let embL := Sum.map (freeEmbL (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂))
                      (freeEmbL (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂))
  let embR := Sum.map (freeEmbR (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂))
                      (freeEmbR (dA₁ := dA₁) (dA₂ := dA₂) (dB₁ := dB₁) (dB₂ := dB₂))
  have heL_inj : Function.Injective embL := freeEmbL_inj.sumMap freeEmbL_inj
  have heR_inj : Function.Injective embR := freeEmbR_inj.sumMap freeEmbR_inj
  have he_disj : ∀ a b, embL a ≠ embR b := by
    rintro (a | a) (b | b) h <;> simp [embL, embR] at h <;> exact freeEmbL_ne_R _ _ h
  let v : EndSpace (dA₁ + dA₂) (dB₁ + dB₂) :=
    (Real.sqrt α : ℂ) • liftVec embL v₁ + (Real.sqrt β : ℂ) • liftVec embR v₂
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      have heq : ⟪v, v⟫_ℂ = 1 := by
        simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          liftVec_inner heL_inj, liftVec_inner heR_inj, liftVec_inner_disjoint he_disj,
          show ⟪liftVec embR v₂, liftVec embL v₁⟫_ℂ = 0 by
            rw [← inner_conj_symm, liftVec_inner_disjoint he_disj, map_zero],
          mul_zero, add_zero, zero_add]
        rw [show ⟪v₁, v₁⟫_ℂ = 1 by rw [inner_self_eq_norm_sq_to_K, hv₁]; norm_num,
            show ⟪v₂, v₂⟫_ℂ = 1 by rw [inner_self_eq_norm_sq_to_K, hv₂]; norm_num]
        simp only [mul_one, Complex.conj_ofReal]
        have h1 : (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) = (α : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt hα
        have h2 : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt hβ
        rw [h1, h2]; norm_cast
      rw [← re_inner_self_eq_norm_sq, heq]; simp
    nlinarith only [hsq, norm_nonneg v]
  have hzeroL : ∀ u : EuclideanSpace ℂ (FreeIdx dA₁ dB₁),
      (0 : Matrix (FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) (FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) ℂ).toEuclideanLin
        (liftVec freeEmbL u) =
        liftVec freeEmbL ((0 : Matrix (FreeIdx dA₁ dB₁) (FreeIdx dA₁ dB₁) ℂ).toEuclideanLin u) := by
    intro u; simp [liftVec]
  have hzeroR : ∀ u : EuclideanSpace ℂ (FreeIdx dA₂ dB₂),
      (0 : Matrix (FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) (FreeIdx (dA₁ + dA₂) (dB₁ + dB₂)) ℂ).toEuclideanLin
        (liftVec freeEmbR u) =
        liftVec freeEmbR ((0 : Matrix (FreeIdx dA₂ dB₂) (FreeIdx dA₂ dB₂) ℂ).toEuclideanLin u) := by
    intro u; simp [liftVec]
  have hg := fun x y => gram_dsum_block U₁ V₁ U₂ V₂ x y
  have hE_L : (Emat U V).toEuclideanLin (liftVec embL v₁) =
      liftVec embL ((Emat U₁ V₁).toEuclideanLin v₁) :=
    fromBlocks_mul_lift _ _ _ _ _ _ _ _ hzeroL
      (block_mul_lift (hg (0, 0) (1, 1)).1 (hg (0, 0) (1, 1)).2.1)
      (block_mul_lift (hg (1, 1) (0, 0)).1 (hg (1, 1) (0, 0)).2.1) hzeroL v₁
  have hE_R : (Emat U V).toEuclideanLin (liftVec embR v₂) =
      liftVec embR ((Emat U₂ V₂).toEuclideanLin v₂) :=
    fromBlocks_mul_lift _ _ _ _ _ _ _ _ hzeroR
      (block_mul_liftR (hg (0, 0) (1, 1)).1 (hg (0, 0) (1, 1)).2.2)
      (block_mul_liftR (hg (1, 1) (0, 0)).1 (hg (1, 1) (0, 0)).2.2) hzeroR v₂
  have hB_L : (Bmat U V).toEuclideanLin (liftVec embL v₁) =
      liftVec embL ((Bmat U₁ V₁).toEuclideanLin v₁) :=
    fromBlocks_mul_lift _ _ _ _ _ _ _ _
      (block_mul_lift (hg (0, 1) (0, 0)).1 (hg (0, 1) (0, 0)).2.1)
      (block_mul_lift (hg (0, 1) (1, 1)).1 (hg (0, 1) (1, 1)).2.1)
      (block_mul_lift (hg (1, 0) (0, 0)).1 (hg (1, 0) (0, 0)).2.1)
      (block_mul_lift (hg (1, 0) (1, 1)).1 (hg (1, 0) (1, 1)).2.1) v₁
  have hB_R : (Bmat U V).toEuclideanLin (liftVec embR v₂) =
      liftVec embR ((Bmat U₂ V₂).toEuclideanLin v₂) :=
    fromBlocks_mul_lift _ _ _ _ _ _ _ _
      (block_mul_liftR (hg (0, 1) (0, 0)).1 (hg (0, 1) (0, 0)).2.2)
      (block_mul_liftR (hg (0, 1) (1, 1)).1 (hg (0, 1) (1, 1)).2.2)
      (block_mul_liftR (hg (1, 0) (0, 0)).1 (hg (1, 0) (0, 0)).2.2)
      (block_mul_liftR (hg (1, 0) (1, 1)).1 (hg (1, 0) (1, 1)).2.2) v₂
  have hM_L : ∀ u, (Mmat U V).toEuclideanLin (liftVec embL u) =
      liftVec embL ((Mmat U₁ V₁).toEuclideanLin u) :=
    fromBlocks_mul_lift _ _ _ _ _ _ _ _ hzeroL
      (block_mul_lift (hg (0, 1) (1, 0)).1 (hg (0, 1) (1, 0)).2.1)
      (block_mul_lift (hg (1, 0) (0, 1)).1 (hg (1, 0) (0, 1)).2.1) hzeroL
  have hM_R : ∀ u, (Mmat U V).toEuclideanLin (liftVec embR u) =
      liftVec embR ((Mmat U₂ V₂).toEuclideanLin u) :=
    fromBlocks_mul_lift _ _ _ _ _ _ _ _ hzeroR
      (block_mul_liftR (hg (0, 1) (1, 0)).1 (hg (0, 1) (1, 0)).2.2)
      (block_mul_liftR (hg (1, 0) (0, 1)).1 (hg (1, 0) (0, 1)).2.2) hzeroR
  refine ⟨dA₁ + dA₂, dB₁ + dB₂, by omega, by omega, U, V, hU, hV, v, hv_norm, ?_, ?_⟩
  · have hM₁ := Mmat_isHermitian U₁ V₁
    have hM₂ := Mmat_isHermitian U₂ V₂
    let uFam : MixIdx dA₁ dB₁ ⊕ MixIdx dA₂ dB₂ → MixSpace (dA₁ + dA₂) (dB₁ + dB₂)
      | .inl i => liftVec embL (hM₁.eigenvectorBasis i)
      | .inr j => liftVec embR (hM₂.eigenvectorBasis j)
    let μFam : MixIdx dA₁ dB₁ ⊕ MixIdx dA₂ dB₂ → Pt
      | .inl i => ⟨hM₁.eigenvalues i, Mmat_eigenvalue_mem_Icc hU₁ hV₁ i⟩
      | .inr j => ⟨hM₂.eigenvalues j, Mmat_eigenvalue_mem_Icc hU₂ hV₂ j⟩
    have huFam : Orthonormal ℂ uFam := by
      rw [orthonormal_iff_ite]
      rintro (i₁ | j₁) (i₂ | j₂)
      · simp [uFam, liftVec_inner heL_inj, orthonormal_iff_ite.mp hM₁.eigenvectorBasis.orthonormal]
      · simp [uFam, liftVec_inner_disjoint he_disj]
      · simp only [uFam, reduceCtorEq, ↓reduceIte]
        rw [← inner_conj_symm, liftVec_inner_disjoint he_disj, map_zero]
      · simp [uFam, liftVec_inner heR_inj, orthonormal_iff_ite.mp hM₂.eigenvectorBasis.orthonormal]
    have heigFam : ∀ k, (Mmat U V).toEuclideanLin (uFam k) = ((μFam k).val : ℂ) • uFam k := by
      rintro (i | j)
      · simp only [uFam, μFam, hM_L]
        have he1 : (Mmat U₁ V₁).toEuclideanLin (hM₁.eigenvectorBasis i) =
            (hM₁.eigenvalues i : ℂ) • hM₁.eigenvectorBasis i := by
          ext p; exact congrArg (fun w => w p) (hM₁.mulVec_eigenvectorBasis i)
        rw [he1, liftVec_smul]
      · simp only [uFam, μFam, hM_R]
        have he2 : (Mmat U₂ V₂).toEuclideanLin (hM₂.eigenvectorBasis j) =
            (hM₂.eigenvalues j : ℂ) • hM₂.eigenvectorBasis j := by
          ext p; exact congrArg (fun w => w p) (hM₂.mulVec_eigenvectorBasis j)
        rw [he2, liftVec_smul]
    have hBv : (Bmat U V).toEuclideanLin v =
        (Real.sqrt α : ℂ) • liftVec embL ((Bmat U₁ V₁).toEuclideanLin v₁) +
        (Real.sqrt β : ℂ) • liftVec embR ((Bmat U₂ V₂).toEuclideanLin v₂) := by
      simp [v, map_add, map_smul, hB_L, hB_R]
    have hmem : (Bmat U V).toEuclideanLin v ∈ Submodule.span ℂ (Set.range uFam) := by
      rw [hBv]
      apply Submodule.add_mem <;> apply Submodule.smul_mem
      · rw [← hM₁.eigenvectorBasis.sum_repr' ((Bmat U₁ V₁).toEuclideanLin v₁), liftVec_sum]
        have hl : (∑ i, liftVec embL (⟪hM₁.eigenvectorBasis i, (Bmat U₁ V₁).toEuclideanLin v₁⟫_ℂ •
            hM₁.eigenvectorBasis i)) =
            ∑ i, ⟪hM₁.eigenvectorBasis i, (Bmat U₁ V₁).toEuclideanLin v₁⟫_ℂ • uFam (.inl i) :=
          Finset.sum_congr rfl fun i _ => liftVec_smul embL _ _
        rw [hl]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩)
      · rw [← hM₂.eigenvectorBasis.sum_repr' ((Bmat U₂ V₂).toEuclideanLin v₂), liftVec_sum]
        have hl : (∑ j, liftVec embR (⟪hM₂.eigenvectorBasis j, (Bmat U₂ V₂).toEuclideanLin v₂⟫_ℂ •
            hM₂.eigenvectorBasis j)) =
            ∑ j, ⟪hM₂.eigenvectorBasis j, (Bmat U₂ V₂).toEuclideanLin v₂⟫_ℂ • uFam (.inr j) :=
          Finset.sum_congr rfl fun j _ => liftVec_smul embR _ _
        rw [hl]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr j, rfl⟩)
    rw [spectralLawPt_of_orthonormal_eigenvectors hU hV _ uFam huFam μFam heigFam hmem,
        Fintype.sum_sum_type]
    change (α • z₁ + β • z₂).1 = _
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hz₁_1, hz₂_1]
    simp only [spectralLawPt, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => congrArg (Finsupp.single _) ?_
      rw [hBv, inner_add_right, inner_smul_right, inner_smul_right]
      simp only [uFam, liftVec_inner heL_inj, liftVec_inner_disjoint he_disj,
        mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg α),
        mul_pow, Real.sq_sqrt hα]
    · refine Finset.sum_congr rfl fun j _ => congrArg (Finsupp.single _) ?_
      rw [hBv, inner_add_right, inner_smul_right, inner_smul_right]
      have hd : ⟪liftVec embR (hM₂.eigenvectorBasis j),
          liftVec embL ((Bmat U₁ V₁).toEuclideanLin v₁)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, liftVec_inner_disjoint he_disj, map_zero]
      simp only [uFam, hd, liftVec_inner heR_inj, mul_zero, zero_add, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg β), mul_pow, Real.sq_sqrt hβ]
  · change (α • z₁ + β • z₂).2 = _
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hz₁_2, hz₂_2]
    have hE_re : (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re =
        α * (⟪v₁, (Emat U₁ V₁).toEuclideanLin v₁⟫_ℂ).re +
        β * (⟪v₂, (Emat U₂ V₂).toEuclideanLin v₂⟫_ℂ).re := by
      simp only [v, map_add, map_smul, hE_L, hE_R, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, liftVec_inner heL_inj, liftVec_inner heR_inj,
        liftVec_inner_disjoint he_disj,
        show ⟪liftVec embR v₂, liftVec embL ((Emat U₁ V₁).toEuclideanLin v₁)⟫_ℂ = 0 by
          rw [← inner_conj_symm, liftVec_inner_disjoint he_disj, map_zero],
        mul_zero, add_zero, zero_add, Complex.conj_ofReal, Complex.add_re]
      have h1 : (Real.sqrt α : ℂ) * ((Real.sqrt α : ℂ) * ⟪v₁, (Emat U₁ V₁).toEuclideanLin v₁⟫_ℂ) =
          (α : ℂ) * ⟪v₁, (Emat U₁ V₁).toEuclideanLin v₁⟫_ℂ := by
        rw [← mul_assoc]; norm_cast; rw [Real.mul_self_sqrt hα]
      have h2 : (Real.sqrt β : ℂ) * ((Real.sqrt β : ℂ) * ⟪v₂, (Emat U₂ V₂).toEuclideanLin v₂⟫_ℂ) =
          (β : ℂ) * ⟪v₂, (Emat U₂ V₂).toEuclideanLin v₂⟫_ℂ := by
        rw [← mul_assoc]; norm_cast; rw [Real.mul_self_sqrt hβ]
      rw [h1, h2]; simp
    simp only [smul_eq_mul]; rw [hE_re]; linear_combination s * hαβ

/-! ### Phase flag theorem: `∀ x ∈ [-2, 2], (Phase.law x, s) ∈ PhysPairs s` -/

private def swapReg1 : Matrix (Reg 1) (Reg 1) ℂ :=
  fun ⟨q₁, q₂, e⟩ ⟨q₁', q₂', e'⟩ => if q₁ = q₂' ∧ q₂ = q₁' ∧ e = e' then 1 else 0

private def phaseReg1 (z : ℂ) : Matrix (Reg 1) (Reg 1) ℂ :=
  fun ⟨q₁, q₂, e⟩ ⟨q₁', q₂', e'⟩ =>
    if q₁ = q₁' ∧ q₂ = q₂' ∧ e = e' then (if q₁ = 0 then star z else z) else 0

private theorem swapReg1_unitary : swapReg1 ∈ Matrix.unitaryGroup (Reg 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext ⟨q₁, q₂, e⟩ ⟨q₁', q₂', e'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, swapReg1, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Prod.mk.injEq]
  fin_cases q₁ <;> fin_cases q₂ <;> fin_cases q₁' <;> fin_cases q₂' <;>
    simp [Fin.eq_zero e, Fin.eq_zero e']

private theorem phaseReg1_unitary {z : ℂ} (hz : z * star z = 1) :
    phaseReg1 z ∈ Matrix.unitaryGroup (Reg 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext ⟨q₁, q₂, e⟩ ⟨q₁', q₂', e'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, phaseReg1, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Prod.mk.injEq]
  have hz1 : z * starRingEnd ℂ z = 1 := hz
  have hz2 : starRingEnd ℂ z * z = 1 := by rw [mul_comm]; exact hz1
  fin_cases q₁ <;> fin_cases q₂ <;> fin_cases q₁' <;> fin_cases q₂' <;>
    simp [Fin.eq_zero e, Fin.eq_zero e', hz1, hz2]

theorem phase_flag_mem (s : ℝ) (x : Pt) :
    (Clone2.Duality.Phase.law x, s) ∈ PhysPairs s := by
  have hrad : 0 ≤ 1 - (x.val / 2) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr x.property.2) (sub_nonneg.mpr x.property.1)]
  let a : ℝ := x.val / 2
  let b : ℝ := Real.sqrt (1 - (x.val / 2) ^ 2)
  let z : ℂ := ⟨a, b⟩
  have hab : a ^ 2 + b ^ 2 = 1 := by dsimp [a, b]; rw [Real.sq_sqrt hrad]; ring
  have hz_unit : z * star z = 1 := by
    apply Complex.ext
    · simp [z, mul_comm]; linarith [hab]
    · simp [z]; ring
  have hz_sum : z + star z = (x.val : ℂ) := by apply Complex.ext <;> simp [z, a] <;> ring
  let U : Challenge → Matrix (Reg 1) (Reg 1) ℂ
    | (0, 0) => 1 | (0, 1) => 1 | (1, 0) => swapReg1 | (1, 1) => 1
  let V : Challenge → Matrix (Reg 1) (Reg 1) ℂ
    | (0, 0) => 1 | (0, 1) => swapReg1 | (1, 0) => phaseReg1 z | (1, 1) => 1
  have hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg 1) ℂ := by
    rintro ⟨c1, c2⟩; fin_cases c1 <;> fin_cases c2
    · exact one_mem _
    · exact one_mem _
    · exact swapReg1_unitary
    · exact one_mem _
  have hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg 1) ℂ := by
    rintro ⟨c1, c2⟩; fin_cases c1 <;> fin_cases c2
    · exact one_mem _
    · exact swapReg1_unitary
    · exact phaseReg1_unitary hz_unit
    · exact one_mem _
  let f0 : FreeIdx 1 1 := (0, 0, 0, 0)
  let v : EndSpace 1 1 := EuclideanSpace.single (.inl f0) 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hCmat00 : ∀ (i : Idx 1 1) (f : FreeIdx 1 1),
      Cmat U V (0, 0) i f =
        if i.2.1 = (i.1.1, i.1.2, f.2.2.1) ∧ i.2.2 = (f.1, f.2.1, f.2.2.2) then 1 else 0 := by
    rintro ⟨⟨r1, r2⟩, a, b⟩ ⟨q1, q2, eA, eB⟩
    simp [Cmat, U, V, respOp_one, insK, insEmb, Prod.ext_iff]
  have hCmat01 : ∀ (i : Idx 1 1) (f : FreeIdx 1 1),
      Cmat U V (0, 1) i f =
        if i.2.1 = (i.1.1, f.1, f.2.2.1) ∧ i.2.2 = (i.1.2, f.2.1, f.2.2.2) then 1 else 0 := by
    rintro ⟨⟨r1, r2⟩, ⟨a1, a2, ea⟩, ⟨b1, b2, eb⟩⟩ ⟨q1, q2, eA, eB⟩
    rw [Cmat, Matrix.mul_apply, Finset.sum_eq_single (insEmb (0, 1) (r1, r2) (q1, q2, eA, eB))]
    · simp only [U, V, swapReg1, insK, insEmb, respOp_conjTranspose, respOp, conjTranspose_apply,
        Matrix.one_apply, Prod.mk.injEq, Fin.eq_zero ea, Fin.eq_zero eb, Fin.eq_zero eA,
        Fin.eq_zero eB, and_true, true_and, ↓reduceIte, star_one, star_zero, apply_ite star,
        mul_one, one_mul, mul_ite, mul_zero, ite_mul, zero_mul]
      rcases eq_or_ne a1 r1 with rfl | h1
      · rcases eq_or_ne a2 q1 with rfl | h2
        · rcases eq_or_ne b1 r2 with rfl | h3
          · rcases eq_or_ne b2 q2 with rfl | h4
            · simp
            · simp [h4, Ne.symm h4]
          · simp [h3, Ne.symm h3]
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    · intro k _ hk
      by_cases hkr : k.1 = (r1, r2)
      · simp [insK, hkr, hk]
      · simp [respOp_conjTranspose, respOp, hkr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hCmat10 : ∀ (i : Idx 1 1) (f : FreeIdx 1 1),
      Cmat U V (1, 0) i f =
        if i.2.1 = (i.1.2, f.1, f.2.2.1) ∧ i.2.2 = (i.1.1, f.2.1, f.2.2.2)
        then (if i.1.1 = 0 then z else star z) else 0 := by
    rintro ⟨⟨r1, r2⟩, ⟨a1, a2, ea⟩, ⟨b1, b2, eb⟩⟩ ⟨q1, q2, eA, eB⟩
    rw [Cmat, Matrix.mul_apply, Finset.sum_eq_single (insEmb (1, 0) (r1, r2) (q1, q2, eA, eB))]
    · simp only [U, V, swapReg1, phaseReg1, insK, insEmb, respOp_conjTranspose, respOp,
        conjTranspose_apply, Prod.mk.injEq, Fin.eq_zero ea, Fin.eq_zero eb, Fin.eq_zero eA,
        Fin.eq_zero eB, and_true, true_and, ↓reduceIte, star_one, star_zero, star_star,
        apply_ite star, mul_one, one_mul, mul_ite, mul_zero, ite_mul, zero_mul]
      rcases eq_or_ne a1 r2 with rfl | h1
      · rcases eq_or_ne a2 q1 with rfl | h2
        · rcases eq_or_ne b1 r1 with rfl | h3
          · rcases eq_or_ne b2 q2 with rfl | h4
            · simp
            · simp [h4, Ne.symm h4]
          · simp [h3, Ne.symm h3]
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    · intro k _ hk
      by_cases hkr : k.1 = (r1, r2)
      · simp [insK, hkr, hk]
      · simp [respOp_conjTranspose, respOp, hkr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hz_sum' : z + starRingEnd ℂ z = (x.val : ℂ) := hz_sum
  have hM12 : (Cmat U V (0, 1))ᴴ * Cmat U V (1, 0) = (x.val : ℂ) • 1 := by
    ext ⟨q1, q2, eA, eB⟩ ⟨q1', q2', eA', eB'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ r : Fin 2 × Fin 2,
        (∑ p : Reg 1 × Reg 1, (Cmat U V (0, 1))ᴴ (q1, q2, eA, eB) (r, p) *
            Cmat U V (1, 0) (r, p) (q1', q2', eA', eB')) =
          if r.1 = r.2 ∧ q1 = q1' ∧ q2 = q2' then (if r.1 = 0 then z else star z) else 0 := by
      intro ⟨r1, r2⟩
      rw [Finset.sum_eq_single ((r1, q1, eA), (r2, q2, eB))]
      · simp only [conjTranspose_apply, hCmat01, hCmat10, Fin.eq_zero eA, Fin.eq_zero eB,
          Fin.eq_zero eA', Fin.eq_zero eB', Prod.mk.injEq, and_true, true_and, ↓reduceIte,
          star_one, one_mul]
        by_cases h1 : r1 = r2
        · subst h1
          by_cases h2 : q1 = q1' <;> by_cases h3 : q2 = q2' <;> simp [h2, h3]
        · have h1' : r2 ≠ r1 := Ne.symm h1
          simp [h1, h1']
      · intro p _ hp
        simp only [conjTranspose_apply, hCmat01]
        have : ¬(p.1 = (r1, q1, eA) ∧ p.2 = (r2, q2, eB)) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    by_cases hq1 : q1 = q1' <;> by_cases hq2 : q2 = q2' <;>
      simp [hq1, hq2, Matrix.one_apply, Fin.eq_zero eA, Fin.eq_zero eB, Fin.eq_zero eA',
        Fin.eq_zero eB', hz_sum, hz_sum']
  have hM21 : (Cmat U V (1, 0))ᴴ * Cmat U V (0, 1) = (x.val : ℂ) • 1 := by
    have := congrArg conjTranspose hM12
    simpa [conjTranspose_mul, conjTranspose_smul] using this
  have hB10 : ∀ f : FreeIdx 1 1,
      ((Cmat U V (0, 1))ᴴ * Cmat U V (0, 0)) f f0 = if f = f0 then 2 else 0 := by
    rintro ⟨q1, q2, eA, eB⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ r : Fin 2 × Fin 2,
        (∑ p : Reg 1 × Reg 1, (Cmat U V (0, 1))ᴴ (q1, q2, eA, eB) (r, p) *
            Cmat U V (0, 0) (r, p) f0) =
          if q1 = r.2 ∧ r.2 = 0 ∧ q2 = 0 then 1 else 0 := by
      intro ⟨r1, r2⟩
      rw [Finset.sum_eq_single ((r1, q1, eA), (r2, q2, eB))]
      · simp only [conjTranspose_apply, hCmat01, hCmat00, f0, Fin.eq_zero eA, Fin.eq_zero eB,
          Prod.mk.injEq, and_true, true_and, ↓reduceIte, star_one, one_mul]
      · intro p _ hp
        simp only [conjTranspose_apply, hCmat01]
        have : ¬(p.1 = (r1, q1, eA) ∧ p.2 = (r2, q2, eB)) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases q1 <;> fin_cases q2 <;>
      simp [f0, Fin.eq_zero eA, Fin.eq_zero eB] <;> norm_num
  have hB20 : ∀ f : FreeIdx 1 1,
      ((Cmat U V (1, 0))ᴴ * Cmat U V (0, 0)) f f0 = if f = f0 then star z else 0 := by
    rintro ⟨q1, q2, eA, eB⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ r : Fin 2 × Fin 2,
        (∑ p : Reg 1 × Reg 1, (Cmat U V (1, 0))ᴴ (q1, q2, eA, eB) (r, p) *
            Cmat U V (0, 0) (r, p) f0) =
          if r.2 = r.1 ∧ q1 = r.2 ∧ r.1 = 0 ∧ q2 = 0 then star z else 0 := by
      intro ⟨r1, r2⟩
      rw [Finset.sum_eq_single ((r2, q1, eA), (r1, q2, eB))]
      · simp only [conjTranspose_apply, hCmat10, hCmat00, f0, Fin.eq_zero eA, Fin.eq_zero eB,
          Prod.mk.injEq, and_true, true_and, ↓reduceIte, apply_ite star, mul_ite, mul_one, mul_zero]
        by_cases h1 : r2 = r1 <;> by_cases h2 : q1 = r2 <;> by_cases h3 : r1 = 0 <;> by_cases h4 : q2 = 0 <;>
          simp [h1, h2, h3, h4]
      · intro p _ hp
        simp only [conjTranspose_apply, hCmat10]
        have : ¬(p.1 = (r2, q1, eA) ∧ p.2 = (r1, q2, eB)) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases q1 <;> fin_cases q2 <;>
      simp [f0, Fin.eq_zero eA, Fin.eq_zero eB]
  let eL : MixSpace 1 1 := EuclideanSpace.single (.inl f0) 1
  let eR : MixSpace 1 1 := EuclideanSpace.single (.inr f0) 1
  have hBv : (Bmat U V).toEuclideanLin v = (2 : ℂ) • eL + star z • eR := by
    ext (f | f) <;>
      simp [v, eL, eR, Bmat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, EuclideanSpace.single_apply, hB10 f, hB20 f]
  have hMeL : (Mmat U V).toEuclideanLin eL = (x.val : ℂ) • eR := by
    ext (f | f) <;>
      simp [eL, eR, Mmat, hM21, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, EuclideanSpace.single_apply, Matrix.one_apply]
  have hMeR : (Mmat U V).toEuclideanLin eR = (x.val : ℂ) • eL := by
    ext (f | f) <;>
      simp [eL, eR, Mmat, hM12, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, EuclideanSpace.single_apply, Matrix.one_apply]
  let invS2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let u : Fin 2 → MixSpace 1 1
    | 0 => invS2 • (eL + eR)
    | 1 => invS2 • (eL - eR)
  let μ : Fin 2 → Pt
    | 0 => x
    | 1 => Clone2.Duality.Phase.opp x
  have heLL : ⟪eL, eL⟫_ℂ = 1 := by simp [eL]
  have heRR : ⟪eR, eR⟫_ℂ = 1 := by simp [eR]
  have heLR : ⟪eL, eR⟫_ℂ = 0 := by simp [eL, eR, EuclideanSpace.inner_single_right]
  have heRL : ⟪eR, eL⟫_ℂ = 0 := by simp [eL, eR, EuclideanSpace.inner_single_right]
  have hinvS2_conj : starRingEnd ℂ invS2 = invS2 := Complex.conj_ofReal _
  have hinvS2_sq : invS2 * invS2 + invS2 * invS2 = 1 := by
    have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ + (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 := by
      have hsq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp; linarith
    dsimp [invS2]; exact_mod_cast h
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [u, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, heLL, heRR, heLR, heRL, hinvS2_conj,
        mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub, Fin.isValue, ↓reduceIte,
        Fin.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero]
    · linear_combination hinvS2_sq
    · ring
    · ring
    · linear_combination hinvS2_sq
  have heig : ∀ j : Fin 2, (Mmat U V).toEuclideanLin (u j) = ((μ j).val : ℂ) • u j := by
    intro j; fin_cases j
    · simp only [u, μ, map_smul, map_add, hMeL, hMeR, smul_add, smul_comm invS2]; rw [add_comm]
    · simp only [u, μ, Clone2.Duality.Phase.opp, map_smul, map_sub, hMeL, hMeR,
        Complex.ofReal_neg, neg_smul, smul_sub, smul_neg, smul_comm invS2]; module
  have hmem : (Bmat U V).toEuclideanLin v ∈ Submodule.span ℂ (Set.range u) := by
    have hmul : (Real.sqrt 2 / 2 : ℂ) * invS2 * 2 = 1 := by
      have h : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 : ℝ)⁻¹ * 2 = 1 := by
        have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        field_simp
      dsimp [invS2]
      simpa using congrArg (fun r : ℝ => (r : ℂ)) h
    have h1 : eL = (Real.sqrt 2 / 2 : ℂ) • (u 0 + u 1) := by
      simp only [u, ← smul_add, add_add_sub_cancel, smul_smul]
      rw [show (eL + eL) = (2 : ℂ) • eL by module, smul_smul, hmul, one_smul]
    have h2 : eR = (Real.sqrt 2 / 2 : ℂ) • (u 0 - u 1) := by
      simp only [u, ← smul_sub, add_sub_sub_cancel, smul_smul]
      rw [show (eR + eR) = (2 : ℂ) • eR by module, smul_smul, hmul, one_smul]
    rw [hBv, h1, h2]
    have hu0 : u 0 ∈ Submodule.span ℂ (Set.range u) := Submodule.subset_span ⟨0, rfl⟩
    have hu1 : u 1 ∈ Submodule.span ℂ (Set.range u) := Submodule.subset_span ⟨1, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hu0 hu1)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hu0 hu1)))
  refine ⟨1, 1, by norm_num, by norm_num, U, V, hU, hV, v, hv, ?_, ?_⟩
  · rw [spectralLawPt_of_orthonormal_eigenvectors hU hV _ u hu μ heig hmem, Fin.sum_univ_two]
    simp only [Clone2.Duality.Phase.law, μ]
    have h0 : ‖⟪u 0, (Bmat U V).toEuclideanLin v⟫_ℂ‖ ^ 2 = Clone2.Duality.Phase.weight x := by
      have hi : ⟪u 0, (Bmat U V).toEuclideanLin v⟫_ℂ = invS2 * (2 + star z) := by
        simp only [u, hBv, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          heLL, heRR, heLR, heRL, hinvS2_conj, mul_one, mul_zero, add_zero, zero_add]; ring
      rw [hi, norm_mul, mul_pow,
          show ‖invS2‖ ^ 2 = 1 / 2 by
            dsimp [invS2]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
          show ‖(2 : ℂ) + star z‖ ^ 2 = (2 + a) ^ 2 + b ^ 2 by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring]
      unfold Clone2.Duality.Phase.weight; dsimp [a] at hab ⊢; linarith
    have h1 : ‖⟪u 1, (Bmat U V).toEuclideanLin v⟫_ℂ‖ ^ 2 =
        Clone2.Duality.Phase.weight (Clone2.Duality.Phase.opp x) := by
      have hi : ⟪u 1, (Bmat U V).toEuclideanLin v⟫_ℂ = invS2 * (2 - star z) := by
        simp only [u, hBv, inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
          heLL, heRR, heLR, heRL, hinvS2_conj, mul_one, mul_zero, add_zero, zero_add]; ring
      rw [hi, norm_mul, mul_pow,
          show ‖invS2‖ ^ 2 = 1 / 2 by
            dsimp [invS2]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
          show ‖(2 : ℂ) - star z‖ ^ 2 = (2 - a) ^ 2 + b ^ 2 by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring]
      unfold Clone2.Duality.Phase.weight Clone2.Duality.Phase.opp; dsimp [a] at hab ⊢; linarith
    rw [h0, h1]
  · have hE0 : (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re = 0 := by
      simp [v, Emat, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Matrix.toEuclideanLin_apply, Matrix.mulVec, Fintype.sum_sum_type,
        EuclideanSpace.single_apply]
    linarith

/-! ### Three-cycle strategy: `cycleLawPt ∈ PhysPairs s` and `(4 + s) / 16 ≤ omega2` -/

/-- Exact three-cycle spectral law `(32/3) δ₂ + (16/3) δ₋₁` on `[-2, 2]`. -/
def cycleLawPt : Clone2.Duality.Law Pt :=
  Finsupp.single ⟨2, by norm_num⟩ (32 / 3) +
  Finsupp.single ⟨-1, by norm_num⟩ (16 / 3)

private def bCode : Fin 8 → Fin 8
  | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 4 | 5 => 7 | 6 => 2 | 7 => 6

private def reg2ToFin8 : Reg 2 → Fin 8
  | (q₁, q₂, e) => ⟨4 * q₁.val + 2 * q₂.val + e.val, by omega⟩

private def fin8ToReg2 (k : Fin 8) : Reg 2 :=
  (⟨k.val / 4, by omega⟩, ⟨(k.val / 2) % 2, by omega⟩, ⟨k.val % 2, by omega⟩)

private def bRegFun (r : Reg 2) : Reg 2 := fin8ToReg2 (bCode (reg2ToFin8 r))

private def bRegFunInv (r : Reg 2) : Reg 2 :=
  match reg2ToFin8 r with
  | 0 => fin8ToReg2 0 | 1 => fin8ToReg2 3 | 2 => fin8ToReg2 6 | 3 => fin8ToReg2 1
  | 4 => fin8ToReg2 4 | 5 => fin8ToReg2 2 | 6 => fin8ToReg2 7 | 7 => fin8ToReg2 5

private def swap12Reg2 : Reg 2 ≃ Reg 2 where
  toFun | (q₁, q₂, e) => (q₂, q₁, e)
  invFun | (q₁, q₂, e) => (q₂, q₁, e)
  left_inv _ := rfl
  right_inv _ := rfl

private def bPermReg2 : Equiv.Perm (Reg 2) where
  toFun := bRegFun
  invFun := bRegFunInv
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def rPermReg2 : Equiv.Perm (Reg 2) :=
  swap12Reg2.trans (bPermReg2.trans swap12Reg2)

private def permMatInv {K : Type*} [DecidableEq K] (σ : Equiv.Perm K) : Matrix K K ℂ :=
  fun i j => if σ i = j then 1 else 0

private theorem permMatInv_unitary {K : Type*} [Fintype K] [DecidableEq K] (σ : Equiv.Perm K) :
    permMatInv σ ∈ Matrix.unitaryGroup K ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, permMatInv, Matrix.one_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [σ.symm_apply_eq]
  · intro k _ hk; simp [show σ k ≠ i from fun h => hk (by simpa using congrArg σ.symm h)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cycle_law_mem (s : ℝ) : (cycleLawPt, s - 1) ∈ PhysPairs s := by
  let U : Challenge → Matrix (Reg 2) (Reg 2) ℂ
    | (0, 0) => 1 | (0, 1) => permMatInv bPermReg2 | (1, 0) => permMatInv rPermReg2 | (1, 1) => 1
  let V : Challenge → Matrix (Reg 2) (Reg 2) ℂ
    | (0, 0) => 1 | (0, 1) => permMatInv rPermReg2 | (1, 0) => permMatInv bPermReg2 | (1, 1) => 1
  have hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg 2) ℂ := by
    rintro ⟨c1, c2⟩; fin_cases c1 <;> fin_cases c2
    · exact one_mem _
    · exact permMatInv_unitary _
    · exact permMatInv_unitary _
    · exact one_mem _
  have hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg 2) ℂ := by
    rintro ⟨c1, c2⟩; fin_cases c1 <;> fin_cases c2
    · exact one_mem _
    · exact permMatInv_unitary _
    · exact permMatInv_unitary _
    · exact one_mem _
  -- Insertion columns as deterministic maps `r ↦ (a, b)` for each `(x, f)`.
  let colA : Challenge → Fin 2 × Fin 2 → FreeIdx 2 2 → Reg 2
    | (0, 0), (r1, r2), (_, _, eA, _) => (r1, r2, eA)
    | (1, 1), _, (a1, a2, eA, _) => (a1, a2, eA)
    | (0, 1), (r1, _), (a2, _, eA, _) => bPermReg2 (r1, a2, eA)
    | (1, 0), (_, r2), (a1, _, eA, _) => rPermReg2 (a1, r2, eA)
  let colB : Challenge → Fin 2 × Fin 2 → FreeIdx 2 2 → Reg 2
    | (0, 0), _, (b1, b2, _, eB) => (b1, b2, eB)
    | (1, 1), (r1, r2), (_, _, _, eB) => (r1, r2, eB)
    | (0, 1), (_, r2), (_, b1, _, eB) => rPermReg2 (b1, r2, eB)
    | (1, 0), (r1, _), (_, b2, _, eB) => bPermReg2 (r1, b2, eB)
  have hCmat : ∀ (x : Challenge) (i : Idx 2 2) (f : FreeIdx 2 2),
      Cmat U V x i f = if i.2.1 = colA x i.1 f ∧ i.2.2 = colB x i.1 f then 1 else 0 := by
    rintro ⟨x1, x2⟩ ⟨⟨r1, r2⟩, a, b⟩ ⟨q1, q2, eA, eB⟩
    fin_cases x1 <;> fin_cases x2
    · simp [Cmat, U, V, respOp_one, insK, insEmb, colA, colB, Prod.ext_iff]
    · rw [Cmat, Matrix.mul_apply, Finset.sum_eq_single (insEmb (0, 1) (r1, r2) (q1, q2, eA, eB))]
      · by_cases ha : a = colA (0, 1) (r1, r2) (q1, q2, eA, eB) <;>
        by_cases hb : b = colB (0, 1) (r1, r2) (q1, q2, eA, eB) <;>
          simp [U, V, insK, insEmb, colA, colB, respOp_conjTranspose, respOp,
            conjTranspose_apply, permMatInv, ha, hb, eq_comm]
      · intro k _ hk
        by_cases hkr : k.1 = (r1, r2)
        · simp [insK, hkr, hk]
        · simp [respOp_conjTranspose, respOp, hkr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Cmat, Matrix.mul_apply, Finset.sum_eq_single (insEmb (1, 0) (r1, r2) (q1, q2, eA, eB))]
      · by_cases ha : a = colA (1, 0) (r1, r2) (q1, q2, eA, eB) <;>
        by_cases hb : b = colB (1, 0) (r1, r2) (q1, q2, eA, eB) <;>
          simp [U, V, insK, insEmb, colA, colB, respOp_conjTranspose, respOp,
            conjTranspose_apply, permMatInv, ha, hb, eq_comm]
      · intro k _ hk
        by_cases hkr : k.1 = (r1, r2)
        · simp [insK, hkr, hk]
        · simp [respOp_conjTranspose, respOp, hkr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Cmat, U, V, respOp_one, insK, insEmb, colA, colB, Prod.ext_iff]
  have hGram : ∀ (x y : Challenge) (f g : FreeIdx 2 2),
      ((Cmat U V x)ᴴ * Cmat U V y) f g =
        ((∑ r : Fin 2 × Fin 2,
          if colA x r f = colA y r g ∧ colB x r f = colB y r g then 1 else 0 : ℕ) : ℂ) := by
    intro x y f g
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (colA x r f, colB x r f)]
    · simp [conjTranspose_apply, hCmat]
    · intro p _ hp
      simp only [conjTranspose_apply, hCmat]
      rw [if_neg (fun h => hp (Prod.ext h.1 h.2)), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Basis indices on `FreeIdx 2 2`
  let f0 : FreeIdx 2 2 := (0, 0, 0, 0)
  let f1 : FreeIdx 2 2 := (0, 0, 1, 1)
  let f2 : FreeIdx 2 2 := (1, 1, 0, 0)
  let u1 : FreeIdx 2 2 := (1, 1, 1, 1)
  -- Kernel-verified contraction counts on `Fin 2 × Fin 2 × Fin 2 × Fin 2`!
  have hE03 : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (0, 0) r f = colA (1, 1) r f0 ∧ colB (0, 0) r f = colB (1, 1) r f0 then 1 else 0) +
      (∑ r : Fin 2 × Fin 2, if colA (0, 0) r f = colA (1, 1) r u1 ∧ colB (0, 0) r f = colB (1, 1) r u1 then 1 else 0) =
      if f = f0 ∨ f = u1 then 1 else 0 := by decide +kernel
  have hE30 : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (1, 1) r f = colA (0, 0) r f0 ∧ colB (1, 1) r f = colB (0, 0) r f0 then 1 else 0) +
      (∑ r : Fin 2 × Fin 2, if colA (1, 1) r f = colA (0, 0) r u1 ∧ colB (1, 1) r f = colB (0, 0) r u1 then 1 else 0) =
      if f = f0 ∨ f = u1 then 1 else 0 := by decide +kernel
  have hB01_00 : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (0, 1) r f = colA (0, 0) r f0 ∧ colB (0, 1) r f = colB (0, 0) r f0 then 1 else 0) +
      (∑ r : Fin 2 × Fin 2, if colA (0, 1) r f = colA (0, 0) r u1 ∧ colB (0, 1) r f = colB (0, 0) r u1 then 1 else 0) =
      if f = f0 ∨ f = f1 then 2 else 0 := by decide +kernel
  have hB01_11 : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (0, 1) r f = colA (1, 1) r f0 ∧ colB (0, 1) r f = colB (1, 1) r f0 then 1 else 0) +
      (∑ r : Fin 2 × Fin 2, if colA (0, 1) r f = colA (1, 1) r u1 ∧ colB (0, 1) r f = colB (1, 1) r u1 then 1 else 0) =
      if f = f0 ∨ f = f1 then 2 else 0 := by decide +kernel
  have hB10_00 : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (1, 0) r f = colA (0, 0) r f0 ∧ colB (1, 0) r f = colB (0, 0) r f0 then 1 else 0) +
      (∑ r : Fin 2 × Fin 2, if colA (1, 0) r f = colA (0, 0) r u1 ∧ colB (1, 0) r f = colB (0, 0) r u1 then 1 else 0) =
      if f = f0 ∨ f = f1 then 2 else 0 := by decide +kernel
  have hB10_11 : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (1, 0) r f = colA (1, 1) r f0 ∧ colB (1, 0) r f = colB (1, 1) r f0 then 1 else 0) +
      (∑ r : Fin 2 × Fin 2, if colA (1, 0) r f = colA (1, 1) r u1 ∧ colB (1, 0) r f = colB (1, 1) r u1 then 1 else 0) =
      if f = f0 ∨ f = f1 then 2 else 0 := by decide +kernel
  have hM12_g : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (0, 1) r f = colA (1, 0) r f0 ∧ colB (0, 1) r f = colB (1, 0) r f0 then 1 else 0) +
      (∑ r : Fin 2 × Fin 2, if colA (0, 1) r f = colA (1, 0) r f1 ∧ colB (0, 1) r f = colB (1, 0) r f1 then 1 else 0) =
      (if f = f0 ∨ f = f1 then 1 else 0) + (if f = f2 then 2 else 0) := by decide +kernel
  have hM12_g2 : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (0, 1) r f = colA (1, 0) r f2 ∧ colB (0, 1) r f = colB (1, 0) r f2 then 1 else 0) =
      if f = f0 ∨ f = f1 then 1 else 0 := by decide +kernel
  have hM21_g : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (1, 0) r f = colA (0, 1) r f0 ∧ colB (1, 0) r f = colB (0, 1) r f0 then 1 else 0) +
      (∑ r : Fin 2 × Fin 2, if colA (1, 0) r f = colA (0, 1) r f1 ∧ colB (1, 0) r f = colB (0, 1) r f1 then 1 else 0) =
      (if f = f0 ∨ f = f1 then 1 else 0) + (if f = f2 then 2 else 0) := by decide +kernel
  have hM21_g2 : ∀ f : FreeIdx 2 2,
      (∑ r : Fin 2 × Fin 2, if colA (1, 0) r f = colA (0, 1) r f2 ∧ colB (1, 0) r f = colB (0, 1) r f2 then 1 else 0) =
      if f = f0 ∨ f = f1 then 1 else 0 := by decide +kernel
  -- Define v, e1, e2
  let v : EndSpace 2 2 :=
    (1 / 2 : ℂ) • (EuclideanSpace.single (.inl f0) 1 + EuclideanSpace.single (.inl u1) 1 +
                   EuclideanSpace.single (.inr f0) 1 + EuclideanSpace.single (.inr u1) 1)
  have hv_norm : ‖v‖ = 1 := by
    have : ⟪v, v⟫_ℂ = 1 := by
      simp only [v, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        EuclideanSpace.inner_single_right, EuclideanSpace.single_apply, Pi.single_apply,
        f0, u1, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
        Fin.zero_eta, Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte,
        map_div₀, map_one, map_ofNat, map_zero]
      norm_num
    nlinarith [norm_nonneg v, show ‖v‖ ^ 2 = 1 by rw [← re_inner_self_eq_norm_sq, this]; simp]
  have hEv : (Emat U V).toEuclideanLin v = v := by
    ext (f | f)
    · simp only [v, Emat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
        Pi.add_apply, EuclideanSpace.single_apply, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, add_zero]
      rw [← add_mul, hGram, hGram, ← Nat.cast_add, hE03 f]
      by_cases h0 : f = f0 <;> by_cases h1 : f = u1 <;> simp [h0, h1, f0, u1]
    · simp only [v, Emat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
        Pi.add_apply, EuclideanSpace.single_apply, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, zero_add]
      rw [← add_mul, hGram, hGram, ← Nat.cast_add, hE30 f]
      by_cases h0 : f = f0 <;> by_cases h1 : f = u1 <;> simp [h0, h1, f0, u1]
  let e1 : MixSpace 2 2 :=
    (1 / 2 : ℂ) • (EuclideanSpace.single (.inl f0) 1 + EuclideanSpace.single (.inl f1) 1 +
                   EuclideanSpace.single (.inr f0) 1 + EuclideanSpace.single (.inr f1) 1)
  let e2 : MixSpace 2 2 :=
    ((Real.sqrt 2)⁻¹ : ℂ) • (EuclideanSpace.single (.inl f2) 1 + EuclideanSpace.single (.inr f2) 1)
  have hBv : (Bmat U V).toEuclideanLin v = (4 : ℂ) • e1 := by
    have h4 : ∀ a b c d : ℂ, a * (1 / 2) + b * (1 / 2) + c * (1 / 2) + d * (1 / 2) =
        ((a + b) + (c + d)) * (1 / 2) := fun _ _ _ _ => by ring
    ext (f | f)
    · simp only [v, e1, Bmat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, EuclideanSpace.single_apply,
        smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, add_zero, zero_add]
      rw [h4, hGram, hGram, hGram, hGram, ← Nat.cast_add, ← Nat.cast_add, hB01_00 f, hB01_11 f]
      by_cases h0 : f = f0 <;> by_cases h1 : f = f1 <;> simp [h0, h1, f0, f1] <;> norm_num
    · simp only [v, e1, Bmat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, EuclideanSpace.single_apply,
        smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, add_zero, zero_add]
      rw [h4, hGram, hGram, hGram, hGram, ← Nat.cast_add, ← Nat.cast_add, hB10_00 f, hB10_11 f]
      by_cases h0 : f = f0 <;> by_cases h1 : f = f1 <;> simp [h0, h1, f0, f1] <;> norm_num
  have hMe1 : (Mmat U V).toEuclideanLin e1 = e1 + (Real.sqrt 2 : ℂ) • e2 := by
    have hs2 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 := by
      have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast mul_inv_cancel₀ this
    ext (f | f)
    · simp only [e1, e2, Mmat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, EuclideanSpace.single_apply,
        smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, add_zero]
      rw [← add_mul, hGram, hGram, ← Nat.cast_add, hM12_g f, hs2]
      by_cases h0 : f = f0 <;> by_cases h1 : f = f1 <;> by_cases h2 : f = f2 <;>
        simp [h0, h1, h2, f0, f1, f2] <;> norm_num
    · simp only [e1, e2, Mmat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, EuclideanSpace.single_apply,
        smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, zero_add]
      rw [← add_mul, hGram, hGram, ← Nat.cast_add, hM21_g f, hs2]
      by_cases h0 : f = f0 <;> by_cases h1 : f = f1 <;> by_cases h2 : f = f2 <;>
        simp [h0, h1, h2, f0, f1, f2] <;> norm_num
  have hMe2 : (Mmat U V).toEuclideanLin e2 = (Real.sqrt 2 : ℂ) • e1 := by
    have hmul2 : ((Real.sqrt 2)⁻¹ : ℂ) = (Real.sqrt 2 : ℂ) * (1 / 2 : ℂ) := by
      have h : (Real.sqrt 2 : ℝ)⁻¹ = Real.sqrt 2 * (1 / 2) := by
        field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hc := congrArg (fun r : ℝ => (r : ℂ)) h
      simpa using hc
    ext (f | f)
    · simp only [e1, e2, Mmat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, EuclideanSpace.single_apply,
        smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, add_zero]
      rw [hGram, hM12_g2 f, hmul2]
      by_cases h0 : f = f0 <;> by_cases h1 : f = f1 <;> simp [h0, h1, f0, f1]
    · simp only [e1, e2, Mmat, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, EuclideanSpace.single_apply,
        smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, zero_add]
      rw [hGram, hM21_g2 f, hmul2]
      by_cases h0 : f = f0 <;> by_cases h1 : f = f1 <;> simp [h0, h1, f0, f1]
  have he11 : ⟪e1, e1⟫_ℂ = 1 := by
    simp only [e1, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.single_apply, Pi.single_apply,
      f0, f1, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
      Fin.zero_eta, Fin.isValue, Fin.reduceEq, and_false, false_and, ↓reduceIte,
      map_div₀, map_one, map_ofNat, map_zero]
    norm_num
  have he22 : ⟪e2, e2⟫_ℂ = 1 := by
    have h2 : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ + (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 := by
      have hsq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp; linarith
    have h2c : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
        ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 := by
      simpa using congrArg (fun r : ℝ => (r : ℂ)) h2
    simp only [e2, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.single_apply, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, Complex.conj_ofReal,
      map_inv₀, map_one, map_zero]
    linear_combination h2c
  have he12 : ⟪e1, e2⟫_ℂ = 0 := by
    simp [e1, e2, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.single_apply, f0, f1, f2]
  have he21 : ⟪e2, e1⟫_ℂ = 0 := by rw [← inner_conj_symm, he12, map_zero]
  let c1 : ℂ := ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)
  let c2 : ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ)
  have hc1_conj : starRingEnd ℂ c1 = c1 := Complex.conj_ofReal _
  have hc2_conj : starRingEnd ℂ c2 = c2 := Complex.conj_ofReal _
  let w : Fin 2 → MixSpace 2 2
    | 0 => c1 • e1 + c2 • e2
    | 1 => c2 • e1 - c1 • e2
  let μ : Fin 2 → Pt
    | 0 => ⟨2, by norm_num⟩
    | 1 => ⟨-1, by norm_num⟩
  have hcsq : c1 * c1 + c2 * c2 = 1 := by
    dsimp [c1, c2]; norm_cast
    have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; linarith
  have hw_ortho : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [w, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, he11, he22, he12, he21, hc1_conj, hc2_conj,
        mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub, Fin.isValue, ↓reduceIte,
        Fin.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero]
    · exact hcsq
    · ring
    · ring
    · linear_combination hcsq
  have heig : ∀ j : Fin 2, (Mmat U V).toEuclideanLin (w j) = ((μ j).val : ℂ) • w j := by
    intro j; fin_cases j
    · simp only [w, μ, map_add, map_smul, hMe1, hMe2, smul_add, smul_smul]
      have h1 : c1 + c2 * (Real.sqrt 2 : ℂ) = 2 * c1 := by dsimp [c1, c2]; norm_cast; ring
      have h2 : c1 * (Real.sqrt 2 : ℂ) = 2 * c2 := by
        dsimp [c1, c2]; norm_cast; field_simp; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [show c1 • e1 + (c1 * (Real.sqrt 2 : ℂ)) • e2 + (c2 * (Real.sqrt 2 : ℂ)) • e1 =
          (c1 + c2 * (Real.sqrt 2 : ℂ)) • e1 + (c1 * (Real.sqrt 2 : ℂ)) • e2 by module, h1, h2]
      push_cast; module
    · simp only [w, μ, map_sub, map_smul, hMe1, hMe2, smul_add, smul_smul]
      have h1 : c2 - c1 * (Real.sqrt 2 : ℂ) = -c2 := by
        dsimp [c1, c2]; norm_cast; field_simp
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      have h2 : c2 * (Real.sqrt 2 : ℂ) = c1 := by dsimp [c1, c2]; norm_cast; ring
      rw [show c2 • e1 + (c2 * (Real.sqrt 2 : ℂ)) • e2 - (c1 * (Real.sqrt 2 : ℂ)) • e1 =
          (c2 - c1 * (Real.sqrt 2 : ℂ)) • e1 + (c2 * (Real.sqrt 2 : ℂ)) • e2 by module, h1, h2]
      push_cast; module
  have he1_decomp : e1 = c1 • w 0 + c2 • w 1 := by
    simp only [w, smul_add, smul_sub, smul_smul]
    rw [show (c1 * c1) • e1 + (c1 * c2) • e2 + ((c2 * c2) • e1 - (c2 * c1) • e2) =
        (c1 * c1 + c2 * c2) • e1 by module, hcsq, one_smul]
  have hmem : (Bmat U V).toEuclideanLin v ∈ Submodule.span ℂ (Set.range w) := by
    rw [hBv, he1_decomp]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
  refine ⟨2, 2, by norm_num, by norm_num, U, V, hU, hV, v, hv_norm, ?_, ?_⟩
  · rw [spectralLawPt_of_orthonormal_eigenvectors hU hV _ w hw_ortho μ heig hmem, Fin.sum_univ_two]
    simp only [cycleLawPt, μ]
    have h0 : ‖⟪w 0, (Bmat U V).toEuclideanLin v⟫_ℂ‖ ^ 2 = 32 / 3 := by
      rw [hBv, show ⟪w 0, (4 : ℂ) • e1⟫_ℂ = 4 * c1 by
        simp only [w, inner_add_left, inner_smul_left, inner_smul_right, he11, he21, hc1_conj,
          hc2_conj, mul_one, mul_zero, add_zero],
        norm_mul, mul_pow]
      dsimp [c1]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h1 : ‖⟪w 1, (Bmat U V).toEuclideanLin v⟫_ℂ‖ ^ 2 = 16 / 3 := by
      rw [hBv, show ⟪w 1, (4 : ℂ) • e1⟫_ℂ = 4 * c2 by
        simp only [w, inner_sub_left, inner_smul_left, inner_smul_right, he11, he21, hc1_conj,
          hc2_conj, mul_one, mul_zero, sub_zero],
        norm_mul, mul_pow]
      dsimp [c2]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [h0, h1]
  · have hE1 : (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re = 1 := by
      rw [hEv, re_inner_self_eq_norm_sq, hv_norm]; norm_num
    linarith

/-- Unconditional lower bound `ω₂ ≥ (4 + s) / 16` at the cubic root `s > 2`,
    `s³ - 2s² - 17s + 2 = 0`, derived directly from `cycle_law_mem`. -/
theorem cycle_lower_bound {s : ℝ} (hs : 2 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    (4 + s) / 16 ≤ omega2 := by
  by_contra hlt
  push_neg at hlt
  let s' : ℝ := max ((2 + s) / 2) (16 * omega2 - 4)
  have hs'2 : 2 < s' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs'lt : s' < s := max_lt (by linarith) (by linarith)
  have hbound : omega2 ≤ (4 + s') / 16 := by linarith [le_max_right ((2 + s) / 2) (16 * omega2 - 4)]
  have hineq := (omega2_le_iff_physPairs hs'2).mp hbound (cycleLawPt, s' - 1) (cycle_law_mem s')
  simp only [cycleLawPt, lin, map_add, Finsupp.linearCombination_single, smul_eq_mul,
    Clone2.Duality.Phase.inverse] at hineq
  rw [sub_neg_eq_add] at hineq
  have h1 : 0 < s' - 2 := by linarith
  have h2 : 0 < s' + 1 := by linarith
  have h3 : 0 < s - 2 := by linarith
  have h4 : 0 < s + 1 := by linarith
  have hcyc_val : (32 / 3) * (1 / (s - 2)) + (16 / 3) * (1 / (s + 1)) = s - 1 := by
    field_simp; linarith only [hc]
  have hm1 : 1 / (s - 2) < 1 / (s' - 2) := one_div_lt_one_div_of_lt h1 (by linarith)
  have hm2 : 1 / (s + 1) < 1 / (s' + 1) := one_div_lt_one_div_of_lt h2 (by linarith)
  linarith

end Clone2.Physical
