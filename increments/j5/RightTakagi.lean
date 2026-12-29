import HollowTwo
import OneDirection
import AdaptRows

/-! Rank-one-negative minimax selection and 2×2 complex symmetric Takagi
factorization with balanced diagonal turn, supplying the partial-transpose
direction lemma for the right half of U171. -/
noncomputable section
open Matrix Set Filter Topology
open scoped ComplexOrder MatrixOrder ComplexConjugate Real
namespace Qutrit.U171
open U117 U711 Ray

/-! ### 1. Selection when each form is nonnegative on a codimension-1 subspace -/

def OneNeg {I : Type} [Fintype I] (A : SqM I) : Prop :=
  ∃ φ : I → ℂ, ∀ w : I → ℂ, star φ ⬝ᵥ w = 0 → 0 ≤ energy A w

theorem unique_worst_one_neg {I : Type} [Fintype I] [DecidableEq I]
    {A : SqM I} {r : ℝ} (ha : A.IsHermitian) (hf : Floor A r)
    (hr : r < 0) (ho : OneNeg A) {u v : I → ℂ}
    (hu : u ∈ unitSet I) (hv : v ∈ unitSet I)
    (h1 : energy A u = r) (h2 : energy A v = r) :
    ∃ c : ℂ, v = c • u := by
  let T := A - r • (1 : SqM I)
  have hp : T.PosSemidef := floor_psd ha hf
  have hz (x : I → ℂ) (hx : x ∈ unitSet I) (he : energy A x = r) : T *ᵥ x = 0 := by
    apply zero_energy hp
    have h : energy (1 : SqM I) x = 1 := by
      rw [energy,one_mulVec,sqLen_dot,Complex.ofReal_re]; exact hx
    unfold T; rw [energy_sub,energy_scale,h,he,mul_one,sub_self]
  let k := star u ⬝ᵥ v
  refine ⟨k,?_⟩
  by_contra hne
  obtain ⟨z,hz1,c,hc,he⟩ := normalize_ne (sub_ne_zero.mpr hne)
  have htz : T *ᵥ z = 0 := by
    have he0 : T *ᵥ (c • z) = 0 := by
      rw [← he,mulVec_sub,mulVec_smul,hz u hu h1,hz v hv h2,smul_zero,sub_zero]
    rw [mulVec_smul] at he0
    exact (smul_eq_zero.mp he0).resolve_left hc
  have horth : star u ⬝ᵥ z = 0 := by
    have hh : star u ⬝ᵥ u = 1 := by
      rw [sqLen_dot,show sqLen u = 1 from hu,Complex.ofReal_one]
    have he0 : star u ⬝ᵥ (c • z) = 0 := by
      rw [← he,dotProduct_sub,dotProduct_smul,hh,smul_eq_mul,mul_one]; exact sub_self _
    rw [dotProduct_smul] at he0
    exact (mul_eq_zero.mp he0).resolve_left hc
  obtain ⟨φ,hφ⟩ := ho
  have hex : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * (star φ ⬝ᵥ u) + b * (star φ ⬝ᵥ z) = 0 := by
    by_cases h0 : star φ ⬝ᵥ u = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h0]⟩
    · exact ⟨-(star φ ⬝ᵥ z),star φ ⬝ᵥ u,Or.inr h0,by ring⟩
  obtain ⟨a,b,hab,hdot⟩ := hex
  let w := a • u + b • z
  have hφw : star φ ⬝ᵥ w = 0 := by
    simp only [w,dotProduct_add,dotProduct_smul,smul_eq_mul]; exact hdot
  have hnn : 0 ≤ energy A w := hφ w hφw
  have hTw : T *ᵥ w = 0 := by
    simp only [w,mulVec_add,mulVec_smul,hz u hu h1,htz,smul_zero,add_zero]
  have heT : energy T w = 0 := by simp [energy,hTw]
  have heA : energy A w = r * sqLen w := by
    unfold T at heT
    have h1 : energy (1 : SqM I) w = sqLen w := by
      rw [energy,one_mulVec,sqLen_dot,Complex.ofReal_re]
    rw [energy_sub,energy_scale,h1] at heT
    linarith
  have hzu : star z ⬝ᵥ u = 0 := by rw [Matrix.star_dotProduct z u,horth,star_zero]
  have huu : star u ⬝ᵥ u = 1 := by rw [sqLen_dot,show sqLen u = 1 from hu,Complex.ofReal_one]
  have hzz : star z ⬝ᵥ z = 1 := by rw [sqLen_dot,show sqLen z = 1 from hz1,Complex.ofReal_one]
  have hsq : sqLen w = ‖a‖^2 + ‖b‖^2 := by
    have hwd : star w ⬝ᵥ w = ((‖a‖^2 + ‖b‖^2 : ℝ) : ℂ) := by
      simp only [w,star_add,star_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
        huu,hzz,horth,hzu,smul_eq_mul,mul_zero,add_zero,zero_add,mul_one,
        Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_add]
    rw [sqLen_dot] at hwd
    exact_mod_cast hwd
  have hpos : 0 < sqLen w := by
    rw [hsq]
    rcases hab with ha0|hb0
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha0)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hb0))
  linarith [mul_neg_of_neg_of_pos hr hpos]

theorem selection_one_neg {I : Type} [Fintype I] [DecidableEq I]
    {K : Set (SqM I)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) (hh : ∀ A ∈ K, A.IsHermitian) (ho : ∀ A ∈ K, OneNeg A)
    (h : ∀ u ∈ unitSet I, ∃ B ∈ K, 0 ≤ energy B u) :
    ∃ A ∈ K, A.PosSemidef := by
  by_cases he : (unitSet I).Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨A,ha,r,hf,hmax⟩ := maximum hk hne v hv
    refine ⟨A,ha,?_⟩
    suffices hp : 0 ≤ r by
      have hs := floor_psd (hh _ ha) hf
      simpa only [sub_add_cancel] using hs.add (PosSemidef.one.smul hp)
    by_contra! hr
    obtain ⟨u,hu,hmin⟩ := compact_unit.exists_isMinOn ⟨v,hv⟩ (energy_cont A).continuousOn
    have h1 : energy A u = r := le_antisymm (hmax _ ha _ (fun _ hz => hmin hz)) (hf _ hu)
    obtain ⟨B,hb,hbu⟩ := h u hu
    have hgood (z : I → ℂ) (hz : z ∈ unitSet I) (he : energy A z = r) : 0 ≤ energy B z := by
      obtain ⟨c,rfl⟩ := unique_worst_one_neg (hh _ ha) hf hr (ho _ ha) hu hz h1 he
      rw [energy_scaled]
      exact mul_nonneg (sq_nonneg _) hbu
    have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht0,ht1,he⟩ := (hl.and (ht.and (floor_step hf hgood hr))).exists
    have hmem := hc ha hb (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel (1:ℝ) t)
    have hle := hmax _ hmem _ he
    linarith only [hle,mul_neg_of_pos_of_neg ht0 hr]
  obtain ⟨A,ha⟩ := hne
  refine ⟨A,ha,psd_of_energy (hh _ ha) (fun z => ?_)⟩
  by_cases hz : z = 0
  · simp [energy,hz]
  obtain ⟨v,hv,_⟩ := normalize_ne hz
  exact (he ⟨v,hv⟩).elim

/-! ### 2. 2×2 Complex Symmetric Takagi Factorization and Balanced Turn -/

theorem unit_sqrt (z : ℂ) : ∃ c : ℂ, star c * c = 1 ∧ c * c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (star z / (‖z‖ : ℂ)) (by decide : 0 < 2)
  rw [pow_two] at hc
  have hnorm : ‖c‖ = 1 := by
    have hsq : ‖c‖^2 = 1 := by
      have h1 := congrArg norm hc
      rw [norm_mul,← sq,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)] at h1
      exact h1
    nlinarith [norm_nonneg c]
  refine ⟨c,?_,?_⟩
  · rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hnorm]; simp
  · rw [hc,div_mul_eq_mul_div,Complex.star_def,mul_comm (conj z),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,sq,Complex.ofReal_mul,mul_div_cancel_right₀ _ hn]

theorem iso_mul {U V : Axis} (hU : IsFrame U) (hV : IsFrame V) : IsFrame (U * V) := by
  have h1 : (U * V)ᴴ * (U * V) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hU.1,one_mul,hV.1]
  exact ⟨h1,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1⟩

theorem iso_diag_phase {c₀ c₁ : ℂ} (h0 : star c₀ * c₀ = 1) (h1 : star c₁ * c₁ = 1) :
    IsFrame (!![c₀,0;0,c₁] : Axis) := by
  change conj c₀ * c₀ = 1 at h0
  change conj c₁ * c₁ = 1 at h1
  have he : (!![c₀,0;0,c₁] : Axis)ᴴ * !![c₀,0;0,c₁] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,h0,h1,one_apply]
  exact ⟨he,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp he⟩

theorem unit_sym_diag {W : Axis} (hW : IsFrame W) (hS : Wᵀ = W) :
    ∃ Q : Axis, ∃ z₀ z₁ : ℂ, IsFrame Q ∧ ‖z₀‖ = 1 ∧ ‖z₁‖ = 1 ∧
      Qᵀ * W * Q = !![z₀,0;0,z₁] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (W i j).re
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (W i j).im
  have hA : A.IsHermitian := by
    ext i j; simp only [A,conjTranspose_apply,of_apply,star_trivial]
    have := congrArg (fun M : Axis => (M i j).re) hS; simpa using this
  have hB : B.IsHermitian := by
    ext i j; simp only [B,conjTranspose_apply,of_apply,star_trivial]
    have := congrArg (fun M : Axis => (M i j).im) hS; simpa using this
  have hAB : A * B = B * A := by
    have he := hW.1
    have hcomm (i j : Fin 2) : ((Wᴴ * W) i j).im = 0 := by
      rw [he,one_apply]; split_ifs <;> simp
    ext i j
    have hij := hcomm i j
    have hre : (A * B - B * A) i j = ((Wᴴ * W) i j).im := by
      have hAi : ∀ r s, (W r s).re = (W s r).re := fun r s =>
        congrArg (fun M : Axis => (M r s).re) hS.symm
      have hBi : ∀ r s, (W r s).im = (W s r).im := fun r s =>
        congrArg (fun M : Axis => (M r s).im) hS.symm
      simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,
        A,B,of_apply,Complex.add_im,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
      rw [hAi 0 i,hAi 1 i,hBi 0 i,hBi 1 i]
      ring
    rw [Matrix.sub_apply] at hre
    linarith
  have hpair (M N : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsHermitian) (hN : N.IsHermitian)
      (hMN : M * N = N * M) :
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ, Pᵀ * P = 1 ∧ (Pᵀ * M * P) 0 1 = 0 ∧ (Pᵀ * N * P) 0 1 = 0 := by
    let P : Matrix (Fin 2) (Fin 2) ℝ := hM.eigenvectorUnitary
    have hP1 : Pᵀ * P = 1 := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.eigenvectorUnitary.property.1
    have hP2 : P * Pᵀ = 1 := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.eigenvectorUnitary.property.2
    have hMd : Pᵀ * M * P = diagonal hM.eigenvalues := by
      simpa only [Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using! hM.conjStarAlgAut_star_eigenvectorUnitary
    by_cases heq : hM.eigenvalues 0 = hM.eigenvalues 1
    · let R : Matrix (Fin 2) (Fin 2) ℝ := hN.eigenvectorUnitary
      have hR1 : Rᵀ * R = 1 := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hN.eigenvectorUnitary.property.1
      have hR2 : R * Rᵀ = 1 := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hN.eigenvectorUnitary.property.2
      have hNd : Rᵀ * N * R = diagonal hN.eigenvalues := by
        simpa only [Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial] using! hN.conjStarAlgAut_star_eigenvectorUnitary
      have hMs : M = hM.eigenvalues 0 • 1 := by
        have hd : diagonal hM.eigenvalues = hM.eigenvalues 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
        calc M = P * (Pᵀ * M * P) * Pᵀ := by
              rw [Matrix.mul_assoc,Matrix.mul_assoc,hP2,mul_one,← Matrix.mul_assoc,hP2,one_mul]
          _ = P * (hM.eigenvalues 0 • 1) * Pᵀ := by rw [hMd,hd]
          _ = hM.eigenvalues 0 • (P * Pᵀ) := by simp
          _ = hM.eigenvalues 0 • 1 := by rw [hP2]
      refine ⟨R,hR1,?_,?_⟩
      · rw [hMs,Matrix.mul_smul,Matrix.smul_mul,mul_one,hR1,Matrix.smul_apply,one_apply_ne (by decide),smul_zero]
      · rw [hNd,diagonal_apply_ne _ (by decide)]
    · have hcomm : diagonal hM.eigenvalues * (Pᵀ * N * P) = (Pᵀ * N * P) * diagonal hM.eigenvalues := by
        rw [← hMd]
        calc (Pᵀ * M * P) * (Pᵀ * N * P)
            = Pᵀ * M * (P * Pᵀ) * N * P := by simp only [Matrix.mul_assoc]
          _ = Pᵀ * (M * N) * P := by rw [hP2,mul_one]; simp only [Matrix.mul_assoc]
          _ = Pᵀ * (N * M) * P := by rw [hMN]
          _ = Pᵀ * N * (P * Pᵀ) * M * P := by rw [hP2,mul_one]; simp only [Matrix.mul_assoc]
          _ = (Pᵀ * N * P) * (Pᵀ * M * P) := by simp only [Matrix.mul_assoc]
      have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) hcomm
      simp only [diagonal_mul,mul_diagonal] at h01
      have hN01 : (Pᵀ * N * P) 0 1 = 0 := by
        by_contra hnz
        exact heq (mul_right_cancel₀ hnz (h01.trans (mul_comm _ _)))
      exact ⟨P,hP1,by rw [hMd,diagonal_apply_ne _ (by decide)],hN01⟩
  obtain ⟨P,hP1,hM01,hN01⟩ := hpair A B hA hB hAB
  let Q : Axis := P.map Complex.ofReal
  have hQ : IsFrame Q := by
    have hh : Qᴴ * Q = 1 := by
      ext i j
      have he := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => (X i j : ℂ)) hP1
      simpa [Q,Matrix.mul_apply,Fin.sum_univ_two,one_apply,apply_ite Complex.ofReal,
        transpose_apply,conjTranspose_apply,Complex.ofReal_add,Complex.ofReal_mul] using he
    exact ⟨hh,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hh⟩
  have hWdecomp : W = A.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
    ext i j
    simp [A,B,mul_comm Complex.I,Complex.re_add_im]
  have hQtW : (Qᵀ * W * Q) 0 1 = 0 := by
    have hr : (Qᵀ * W * Q) 0 1 = (((Pᵀ * A * P) 0 1 : ℝ) : ℂ) +
        Complex.I * (((Pᵀ * B * P) 0 1 : ℝ) : ℂ) := by
      rw [hWdecomp,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
      simp [Q,Matrix.mul_apply,Fin.sum_univ_two,transpose_apply,Complex.ofReal_add,Complex.ofReal_mul]
    rw [hr,hM01,hN01]; simp
  have hQtS : (Qᵀ * W * Q)ᵀ = Qᵀ * W * Q := by
    simp only [transpose_mul,transpose_transpose,hS,Matrix.mul_assoc]
  have h10 : (Qᵀ * W * Q) 1 0 = 0 := by
    have := congrArg (fun M : Axis => M 1 0) hQtS
    simpa [transpose_apply] using this.symm.trans hQtW
  let D := Qᵀ * W * Q
  have hDd : D = !![D 0 0,0;0,D 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D,hQtW,h10]
  have hQT : IsFrame Qᵀ := transpose_iso hQ
  have hDF : IsFrame D := iso_mul (iso_mul hQT hW) hQ
  have hn0 : ‖D 0 0‖ = 1 := by
    have h00 := congrArg (fun M : Axis => M 0 0) hDF.1
    rw [hDd] at h00
    simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm (conj (D 0 0)),
      Complex.mul_conj,Complex.normSq_eq_norm_sq] at h00
    have hr : ‖D 0 0‖ = 1 ∨ ‖D 0 0‖ = -1 := by exact_mod_cast h00
    rcases hr with hr|hr
    · exact hr
    · linarith [norm_nonneg (D 0 0)]
  have hn1 : ‖D 1 1‖ = 1 := by
    have h11 := congrArg (fun M : Axis => M 1 1) hDF.1
    rw [hDd] at h11
    simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm (conj (D 1 1)),
      Complex.mul_conj,Complex.normSq_eq_norm_sq] at h11
    have hr : ‖D 1 1‖ = 1 ∨ ‖D 1 1‖ = -1 := by exact_mod_cast h11
    rcases hr with hr|hr
    · exact hr
    · linarith [norm_nonneg (D 1 1)]
  exact ⟨Q,D 0 0,D 1 1,hQ,hn0,hn1,hDd⟩

theorem sym2_takagi (S : Axis) (hS : Sᵀ = S) :
    ∃ V : Axis, ∃ s₁ s₂ : ℝ, IsFrame V ∧ 0 ≤ s₂ ∧ s₂ ≤ s₁ ∧
      Vᵀ * S * V = !![(s₁ : ℂ),0;0,(s₂ : ℂ)] := by
  let M : Axis := Sᴴ * S
  have hM : M.PosSemidef := posSemidef_conjTranspose_mul_self S
  let U0 : Axis := hM.1.eigenvectorUnitary
  have hU0 : IsFrame U0 := ⟨hM.1.eigenvectorUnitary.property.1,hM.1.eigenvectorUnitary.property.2⟩
  have hdiag0 : U0ᴴ * M * U0 = diagR hM.1.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose] using!
      hM.1.conjStarAlgAut_star_eigenvectorUnitary
  have he_nn (i : Fin 2) : 0 ≤ hM.1.eigenvalues i := hM.eigenvalues_nonneg i
  have hexU : ∃ U : Axis, ∃ e0 e1 : ℝ, IsFrame U ∧ 0 ≤ e1 ∧ e1 ≤ e0 ∧
      Uᴴ * M * U = !![(e0 : ℂ),0;0,(e1 : ℂ)] := by
    rcases le_total (hM.1.eigenvalues 1) (hM.1.eigenvalues 0) with hle|hle
    · refine ⟨U0,hM.1.eigenvalues 0,hM.1.eigenvalues 1,hU0,he_nn 1,hle,?_⟩
      rw [hdiag0]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagR]
    · let J : Axis := Zeta2.interchange
      have hJ : IsFrame J :=
        ⟨Zeta2.interchange_iso,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp Zeta2.interchange_iso⟩
      refine ⟨U0 * J,hM.1.eigenvalues 1,hM.1.eigenvalues 0,iso_mul hU0 hJ,he_nn 0,hle,?_⟩
      have he : (U0 * J)ᴴ * M * (U0 * J) = Jᴴ * (U0ᴴ * M * U0) * J := by
        simp only [conjTranspose_mul,Matrix.mul_assoc]
      rw [he,hdiag0]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J,Zeta2.interchange,diagR,Matrix.mul_apply,Fin.sum_univ_two]
  obtain ⟨U,e0,e1,hU,he1,he10,hUdiag⟩ := hexU
  let s1 := √e0
  let s2 := √e1
  have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
  have hs21 : s2 ≤ s1 := Real.sqrt_le_sqrt he10
  have hs1sq : s1^2 = e0 := Real.sq_sqrt (he1.trans he10)
  have hs2sq : s2^2 = e1 := Real.sq_sqrt he1
  let T : Axis := Uᵀ * S * U
  have hTsym : Tᵀ = T := by
    simp only [T,transpose_mul,transpose_transpose,hS,Matrix.mul_assoc]
  have hThT : Tᴴ * T = !![(e0 : ℂ),0;0,(e1 : ℂ)] := by
    have hUt : (Uᵀ)ᴴ * Uᵀ = 1 := by
      have he : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext i j; rfl
      rw [he,← transpose_mul,hU.2,transpose_one]
    calc Tᴴ * T = Uᴴ * Sᴴ * ((Uᵀ)ᴴ * Uᵀ) * S * U := by
          simp only [T,conjTranspose_mul,Matrix.mul_assoc]
      _ = Uᴴ * M * U := by rw [hUt,mul_one]; simp only [M,Matrix.mul_assoc]
      _ = _ := hUdiag
  have hTTh : T * Tᴴ = !![(e0 : ℂ),0;0,(e1 : ℂ)] := by
    have he (i j : Fin 2) : (T * Tᴴ) i j = (Tᴴ * T) j i := by
      simp only [Matrix.mul_apply,conjTranspose_apply,Fin.sum_univ_two]
      have h0 : T i 0 = T 0 i := congrArg (fun X : Axis => X 0 i) hTsym
      have h1 : T i 1 = T 1 i := congrArg (fun X : Axis => X 1 i) hTsym
      have h2 : T j 0 = T 0 j := congrArg (fun X : Axis => X 0 j) hTsym
      have h3 : T j 1 = T 1 j := congrArg (fun X : Axis => X 1 j) hTsym
      rw [h0,h1,h2,h3]; ring
    ext i j; rw [he,hThT]; fin_cases i <;> fin_cases j <;> simp
  have hdiag_finish (z0 z1 : ℂ) (hd : T = !![z0,0;0,z1]) (hn0 : ‖z0‖ = s1) (hn1 : ‖z1‖ = s2) :
      ∃ V : Axis, ∃ a b : ℝ, IsFrame V ∧ 0 ≤ b ∧ b ≤ a ∧
        Vᵀ * S * V = !![(a : ℂ),0;0,(b : ℂ)] := by
    obtain ⟨c0,hc0,hz0⟩ := unit_sqrt z0
    obtain ⟨c1,hc1,hz1⟩ := unit_sqrt z1
    let D : Axis := !![c0,0;0,c1]
    have hD : IsFrame D := iso_diag_phase hc0 hc1
    refine ⟨U * D,s1,s2,iso_mul hU hD,hs2,hs21,?_⟩
    have he : (U * D)ᵀ * S * (U * D) = Dᵀ * T * D := by
      simp only [T,transpose_mul,Matrix.mul_assoc]
    rw [he,hd]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D,Matrix.mul_apply,Fin.sum_univ_two]
    · rw [show c0 * z0 * c0 = c0 * c0 * z0 by ring,hz0,hn0]
    · rw [show c1 * z1 * c1 = c1 * c1 * z1 by ring,hz1,hn1]
  by_cases h0 : e0 = 0
  · have h1 : e1 = 0 := le_antisymm (he10.trans_eq h0) he1
    have hTz : T = 0 := by
      have h00 := congrArg (fun X : Axis => X 0 0) hThT
      have h11 := congrArg (fun X : Axis => X 1 1) hThT
      rw [h0] at h00; rw [h1] at h11
      simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,of_apply,
        cons_val_zero,cons_val_one,
        Complex.star_def,mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_zero] at h00 h11
      have hre0 : ‖T 0 0‖^2 + ‖T 1 0‖^2 = 0 := by exact_mod_cast h00
      have hre1 : ‖T 0 1‖^2 + ‖T 1 1‖^2 = 0 := by exact_mod_cast h11
      have hsq0 : ‖T 0 0‖^2 = 0 := le_antisymm (by linarith [sq_nonneg ‖T 1 0‖]) (sq_nonneg _)
      have hsq1 : ‖T 0 1‖^2 = 0 := le_antisymm (by linarith [sq_nonneg ‖T 1 1‖]) (sq_nonneg _)
      have hsq2 : ‖T 1 0‖^2 = 0 := le_antisymm (by linarith [sq_nonneg ‖T 0 0‖]) (sq_nonneg _)
      have hsq3 : ‖T 1 1‖^2 = 0 := le_antisymm (by linarith [sq_nonneg ‖T 0 1‖]) (sq_nonneg _)
      ext i j; fin_cases i <;> fin_cases j
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq2)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq3)
    exact ⟨U,0,0,hU,le_rfl,le_rfl,by change T = _; rw [hTz]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  by_cases heq : e1 = e0
  · have hs1pos : 0 < s1 := Real.sqrt_pos.mpr (lt_of_le_of_ne (he1.trans he10) (Ne.symm h0))
    let W : Axis := ((s1⁻¹ : ℝ) : ℂ) • T
    have hWsym : Wᵀ = W := by simp [W,hTsym]
    have hWiso : IsFrame W := by
      have hh : Wᴴ * W = 1 := by
        have hinv : (s1⁻¹ : ℝ) * (s1⁻¹ : ℝ) * e0 = 1 := by rw [← hs1sq]; field_simp [hs1pos.ne']
        simp only [W,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
          Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,hThT,heq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [one_apply]
        · exact_mod_cast hinv
        · exact_mod_cast hinv
      exact ⟨hh,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hh⟩
    obtain ⟨Q,z0,z1,hQ,hz0,hz1,hQW⟩ := unit_sym_diag hWiso hWsym
    obtain ⟨c0,hc0,hr0⟩ := unit_sqrt z0
    obtain ⟨c1,hc1,hr1⟩ := unit_sqrt z1
    let D : Axis := !![c0,0;0,c1]
    have hD : IsFrame D := iso_diag_phase hc0 hc1
    refine ⟨U * Q * D,s1,s2,iso_mul (iso_mul hU hQ) hD,hs2,hs21,?_⟩
    have hse : s2 = s1 := by simp [s1,s2,heq]
    have hT_eq : T = (s1 : ℂ) • W := by
      simp [W,smul_smul,hs1pos.ne']
    have he : (U * Q * D)ᵀ * S * (U * Q * D) = (s1 : ℂ) • (Dᵀ * (Qᵀ * W * Q) * D) := by
      calc (U * Q * D)ᵀ * S * (U * Q * D)
          = Dᵀ * (Qᵀ * (Uᵀ * S * U) * Q) * D := by simp only [transpose_mul,Matrix.mul_assoc]
        _ = Dᵀ * (Qᵀ * ((s1 : ℂ) • W) * Q) * D := by rw [show Uᵀ * S * U = T from rfl,hT_eq]
        _ = (s1 : ℂ) • (Dᵀ * (Qᵀ * W * Q) * D) := by simp [Matrix.smul_mul]
    rw [he,hQW,hse]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D,Matrix.mul_apply,Fin.sum_univ_two]
    · rw [show c0 * z0 * c0 = c0 * c0 * z0 by ring,hr0,hz0]; simp
    · rw [show c1 * z1 * c1 = c1 * c1 * z1 by ring,hr1,hz1]; simp
  · have hcomm : T * !![(e0 : ℂ),0;0,(e1 : ℂ)] = !![(e0 : ℂ),0;0,(e1 : ℂ)] * T := by
      calc T * !![(e0 : ℂ),0;0,(e1 : ℂ)] = T * (Tᴴ * T) := by rw [← hThT]
        _ = (T * Tᴴ) * T := (Matrix.mul_assoc T Tᴴ T).symm
        _ = !![(e0 : ℂ),0;0,(e1 : ℂ)] * T := by rw [hTTh]
    have h01 := congrArg (fun X : Axis => X 0 1) hcomm
    simp [Matrix.mul_apply,Fin.sum_univ_two] at h01
    have hT01 : T 0 1 = 0 := by
      have : T 0 1 * ((e1 : ℂ) - (e0 : ℂ)) = 0 := by linear_combination h01
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (by exact_mod_cast heq))
    have hT10 : T 1 0 = 0 := by
      have := congrArg (fun X : Axis => X 1 0) hTsym
      simpa [transpose_apply] using this.symm.trans hT01
    have hd : T = !![T 0 0,0;0,T 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hT01,hT10]
    have hn0 : ‖T 0 0‖ = s1 := by
      have h00 := congrArg (fun X : Axis => X 0 0) hThT
      rw [hd] at h00
      simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm (conj (T 0 0)),
        Complex.mul_conj,Complex.normSq_eq_norm_sq] at h00
      have hr : ‖T 0 0‖^2 = e0 := by exact_mod_cast h00
      nlinarith [norm_nonneg (T 0 0),Real.sqrt_nonneg e0,hs1sq]
    have hn1 : ‖T 1 1‖ = s2 := by
      have h11 := congrArg (fun X : Axis => X 1 1) hThT
      rw [hd] at h11
      simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm (conj (T 1 1)),
        Complex.mul_conj,Complex.normSq_eq_norm_sq] at h11
      have hr : ‖T 1 1‖^2 = e1 := by exact_mod_cast h11
      nlinarith [norm_nonneg (T 1 1),Real.sqrt_nonneg e1,hs2sq]
    exact hdiag_finish (T 0 0) (T 1 1) hd hn0 hn1

def yTrace (G : Axis) : ℝ :=
  (G * (Gᴴ)ᵀ).trace.re

theorem yTrace_expand (G : Axis) :
    yTrace G = ‖G 0 0‖^2 + ‖G 1 1‖^2 + 2 * (G 0 1 * star (G 1 0)).re := by
  have h1 (z : ℂ) : (z * star z).re = ‖z‖^2 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  have h2 : (G 1 0 * star (G 0 1)).re = (G 0 1 * star (G 1 0)).re := by
    rw [← Complex.conj_re (G 1 0 * star (G 0 1)),map_mul,Complex.star_def,starRingEnd_self_apply]
    ring_nf
  simp only [yTrace,Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,
    transpose_apply,conjTranspose_apply,Complex.add_re,h1,h2]
  ring

theorem yTrace_congr {V : Axis} (hV : IsFrame V) (G : Axis) :
    yTrace (Vᵀ * G * V) = yTrace G := by
  unfold yTrace
  congr 1
  have h1 : ((Vᵀ * G * V)ᴴ)ᵀ = Vᴴ * (Gᴴ)ᵀ * (Vᴴ)ᵀ := by
    simp only [conjTranspose_mul,conjTranspose_transpose,transpose_mul,Matrix.mul_assoc]
    ext i j; rfl
  rw [h1]
  calc (Vᵀ * G * V * (Vᴴ * (Gᴴ)ᵀ * (Vᴴ)ᵀ)).trace
      = (Vᵀ * G * (V * Vᴴ) * (Gᴴ)ᵀ * (Vᴴ)ᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = ((Vᴴ)ᵀ * Vᵀ * (G * (Gᴴ)ᵀ)).trace := by
        rw [hV.2,mul_one,trace_mul_cycle]; simp only [Matrix.mul_assoc]
    _ = (G * (Gᴴ)ᵀ).trace := by rw [← transpose_mul,hV.2,transpose_one,one_mul]

theorem takagi_turn (G : Axis) :
    ∃ V : Axis, ∃ d : ℝ, IsFrame V ∧ 0 ≤ d ∧
      ‖(Vᵀ * G * V) 0 0‖^2 = d ∧
      ‖(Vᵀ * G * V) 1 1‖^2 = d ∧
      4 * d ≤ yTrace G + 2 * ‖G.det‖ := by
  let S : Axis := ((2⁻¹ : ℝ) : ℂ) • (G + Gᵀ)
  have hS : Sᵀ = S := by simp [S,transpose_add,add_comm]
  obtain ⟨V0,s1,s2,hV0,hs2,hs21,hSdiag⟩ := sym2_takagi S hS
  let F : Axis := turn Complex.I
  have hF : IsFrame F := turn_iso (by simp)
  let V := V0 * F
  have hV : IsFrame V := iso_mul hV0 hF
  let G' := Vᵀ * G * V
  let S' := Vᵀ * S * V
  have hS' : S' = !![(((s1 - s2)/2 : ℝ) : ℂ),(((s1 + s2)/2 : ℝ) : ℂ);
                     (((s1 + s2)/2 : ℝ) : ℂ),(((s1 - s2)/2 : ℝ) : ℂ)] := by
    have he : S' = Fᵀ * (V0ᵀ * S * V0) * F := by simp only [S',V,transpose_mul,Matrix.mul_assoc]
    rw [he,hSdiag]
    have hs : (Schmidt.half : ℂ) * (Schmidt.half : ℂ) = (2⁻¹ : ℂ) := by
      rw [← Complex.ofReal_mul,← sq,Schmidt.half_sq]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [F,turn,Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul]
    · rw [show (Schmidt.half : ℂ) * s1 * Schmidt.half +
            Schmidt.half * Complex.I * s2 * (Schmidt.half * Complex.I) =
            ((Schmidt.half : ℂ) * Schmidt.half) * (s1 + Complex.I ^ 2 * s2) by ring,
          hs,Complex.I_sq]; ring
    · rw [show (Schmidt.half : ℂ) * s1 * Schmidt.half +
            -(Schmidt.half * Complex.I * s2 * (Schmidt.half * Complex.I)) =
            ((Schmidt.half : ℂ) * Schmidt.half) * (s1 - Complex.I ^ 2 * s2) by ring,
          hs,Complex.I_sq]; ring
    · rw [show (Schmidt.half : ℂ) * s1 * Schmidt.half +
            -(Schmidt.half * Complex.I * s2 * (Schmidt.half * Complex.I)) =
            ((Schmidt.half : ℂ) * Schmidt.half) * (s1 - Complex.I ^ 2 * s2) by ring,
          hs,Complex.I_sq]; ring
    · rw [show (Schmidt.half : ℂ) * s1 * Schmidt.half +
            Schmidt.half * Complex.I * s2 * (Schmidt.half * Complex.I) =
            ((Schmidt.half : ℂ) * Schmidt.half) * (s1 + Complex.I ^ 2 * s2) by ring,
          hs,Complex.I_sq]; ring
  have hsymG : ((2⁻¹ : ℝ) : ℂ) • (G' + G'ᵀ) = S' := by
    simp only [S',S,G',transpose_mul,transpose_transpose,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  let a : ℂ := ((2⁻¹ : ℝ) : ℂ) * (G' 0 1 - G' 1 0)
  have h00 : G' 0 0 = (((s1 - s2)/2 : ℝ) : ℂ) := by
    have := congrArg (fun M : Axis => M 0 0) hsymG
    rw [hS'] at this
    simp only [Matrix.add_apply,Matrix.smul_apply,transpose_apply,smul_eq_mul,of_apply,
      cons_val_zero,Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_div,
      Complex.ofReal_sub] at this ⊢
    linear_combination this
  have h11 : G' 1 1 = (((s1 - s2)/2 : ℝ) : ℂ) := by
    have := congrArg (fun M : Axis => M 1 1) hsymG
    rw [hS'] at this
    simp only [Matrix.add_apply,Matrix.smul_apply,transpose_apply,smul_eq_mul,of_apply,
      cons_val_zero,cons_val_one,Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_div,
      Complex.ofReal_sub] at this ⊢
    linear_combination this
  have h01 : G' 0 1 = (((s1 + s2)/2 : ℝ) : ℂ) + a := by
    have := congrArg (fun M : Axis => M 0 1) hsymG
    rw [hS'] at this
    simp only [Matrix.smul_apply,Matrix.add_apply,transpose_apply,smul_eq_mul,of_apply,
      cons_val_zero,cons_val_one,Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_div,
      Complex.ofReal_add] at this ⊢
    unfold a; rw [Complex.ofReal_inv,Complex.ofReal_ofNat]; linear_combination this
  have h10 : G' 1 0 = (((s1 + s2)/2 : ℝ) : ℂ) - a := by
    have := congrArg (fun M : Axis => M 1 0) hsymG
    rw [hS'] at this
    simp only [Matrix.smul_apply,Matrix.add_apply,transpose_apply,smul_eq_mul,of_apply,
      cons_val_zero,cons_val_one,Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_div,
      Complex.ofReal_add] at this ⊢
    unfold a; rw [Complex.ofReal_inv,Complex.ofReal_ofNat]; linear_combination this
  have hdet_eq : ‖G'.det‖ = ‖G.det‖ := by
    have hVdet : ‖V.det‖ = 1 := by
      have h1 := congrArg det hV.1
      rw [det_mul,det_conjTranspose,det_one,Complex.star_def,mul_comm,Complex.mul_conj,
        Complex.normSq_eq_norm_sq] at h1
      have hr : ‖V.det‖^2 = 1 := by exact_mod_cast h1
      nlinarith [norm_nonneg V.det]
    simp only [G',det_mul,det_transpose,norm_mul,hVdet,one_mul,mul_one]
  have hdet_G' : G'.det = -(((s1 * s2 : ℝ) : ℂ)) + a^2 := by
    rw [Matrix.det_fin_two,h00,h11,h01,h10]
    push_cast; ring
  have ha_bound : ‖a‖^2 ≤ ‖G.det‖ + s1 * s2 := by
    have h1 : ‖a^2‖ ≤ ‖G'.det‖ + ‖((s1 * s2 : ℝ) : ℂ)‖ := by
      have he : a^2 = G'.det + ((s1 * s2 : ℝ) : ℂ) := by linear_combination -hdet_G'
      rw [he]; exact norm_add_le _ _
    rw [norm_pow,hdet_eq,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hs2.trans hs21) hs2)] at h1
    exact h1
  have hy_eq : yTrace G = s1^2 + s2^2 - 2 * ‖a‖^2 := by
    rw [← yTrace_congr hV G,show Vᵀ * G * V = G' from rfl,yTrace_expand,h00,h11,h01,h10]
    have hre : ((((s1 + s2)/2 : ℝ) : ℂ) + a) * star ((((s1 + s2)/2 : ℝ) : ℂ) - a) =
        (((s1 + s2)^2/4 : ℝ) : ℂ) - a * star a - (((s1 + s2)/2 : ℝ) : ℂ) * (star a - a) := by
      rw [star_sub,Complex.star_def,Complex.conj_ofReal]; push_cast; ring
    have hsub : ((((s1 + s2)/2 : ℝ) : ℂ) * (star a - a)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre,Complex.sub_re,Complex.sub_re,hsub,sub_zero,Complex.ofReal_re,
      Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  refine ⟨V,((s1 - s2)/2)^2,hV,sq_nonneg _,?_,?_,?_⟩
  · change ‖G' 0 0‖^2 = _; rw [h00,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · change ‖G' 1 1‖^2 = _; rw [h11,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · linarith

#print axioms selection_one_neg
#print axioms sym2_takagi
#print axioms takagi_turn
end Qutrit.U171
