import depth.Fixed

/-! The worst possible missed score at an arbitrary fixed determinant size. -/
noncomputable section
namespace Clone2.Depth
open Matrix Polynomial Set Clone2.Physical Clone2.Duality Clone2.Hankel Clone2.Envelopes
open Clone2.Duality.Phase (inverse)
open scoped InnerProductSpace ComplexOrder
variable {s : ℝ} {m : ℕ}

theorem budget (s : ℝ) {z : Datum Pt} (hz : z ∈ PhysPairs s) : z.2 ≤ s+1 := by
  obtain ⟨a,b,ha,hb,U,V,hU,hV,v,hv,_,he⟩ := hz
  have hw : (Emat U V)ᴴ * Emat U V = 1 := by
    rw [(Emat_isHermitian U V).eq, Emat_mul_self hU hV]
  have hsq : ‖(Emat U V).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [←re_inner_self_eq_norm_sq,←re_inner_self_eq_norm_sq,←LinearMap.adjoint_inner_right,
      ←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,←LinearMap.comp_apply,
      ←Matrix.toLpLin_mul 2 2 2,hw,Matrix.toLpLin_one,LinearMap.id_apply]
  have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have h := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm v ((Emat U V).toEuclideanLin v))
  rw [hnorm,hv,one_mul] at h
  rw [he]
  linarith only [(abs_le.mp h).1]

theorem cheb_vec (hs : 2 < s) (m : ℕ) :
    ∃ v : Coef (m+1), v 0 = 1 ∧ ∀ x : Pt,
      powVec (m+1) (s-x.val) ⬝ᵥ v = wave (m+1) x.val / amp s m := by
  let q := (Chebyshev.T ℝ ((m+1:ℕ):ℤ)).comp (C (s/2) - C (1/2:ℝ)*X)
  have hd : q.natDegree ≤ m+1 := by
    unfold q
    rw [natDegree_comp,Chebyshev.natDegree_T,Int.natAbs_natCast]
    calc
      _ ≤ (m+1)*1 := Nat.mul_le_mul_left _ ((natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
      _ = _ := Nat.mul_one _
  obtain ⟨u,hu⟩ := poly_vec hd
  have he (x : ℝ) : powVec (m+1) (s-x) ⬝ᵥ u = wave (m+1) x := by
    rw [hu]
    simp only [q,eval_comp,eval_sub,eval_mul,eval_C,eval_X,wave]
    rw [show s/2-1/2*(s-x) = x/2 by ring]
  have h0 := he s
  rw [sub_self,zero_eval] at h0
  have ha : 0 < amp s m := by linarith [amp_one hs m]
  refine ⟨(amp s m)⁻¹ • u,?_,?_⟩
  · change (amp s m)⁻¹ * u 0 = 1
    rw [h0]
    exact inv_mul_cancel₀ ha.ne'
  · intro x
    rw [dotProduct_smul,smul_eq_mul,he,div_eq_inv_mul]

def power (s : ℝ) (m : ℕ) := (amp s m)^2-1

theorem power_pos (hs : 2 < s) (m : ℕ) : 0 < power s m := by
  unfold power
  nlinarith [amp_one hs m]

theorem relative (hs : 2 < s) (h : safe s (m+1)) {z : Datum Pt} (hz : z ∈ PhysPairs s) :
    power s m * lin (inverse s) z.1 ≤ (power s m+1)*z.2 := by
  obtain ⟨v,hv,he⟩ := cheb_vec hs m
  have hd := power_pos hs m
  have ht : power s m * lin (inverse s) z.1 ≤ (power s m + 1)*lin (fee s v) z.1 := by
    apply lin_cmp (PhysPairs_positive s _ hz)
    intro x
    have hb := wave_range (m+1) x.property
    have hsq : wave (m+1) x.val ^2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hb.1)]
    have ha : 0 < amp s m := by linarith [amp_one hs m]
    rw [fee,he,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg zero_le_one
      (sub_nonneg.mpr (x.property.2.trans hs.le)))
    rw [power,sub_add_cancel,mul_sub,mul_one,div_pow,mul_div_cancel₀ _ (sq_pos_of_pos ha).ne']
    linarith
  exact ht.trans (mul_le_mul_of_nonneg_left (safe_test hs h hz v hv) (by positivity))

def allowance (s : ℝ) (m : ℕ) :=
  (s+1)*(s+2)/((2*s+3)*power s m)

theorem allowance_pos (hs : 2 < s) (m : ℕ) : 0 < allowance s m := by
  have hp := power_pos hs m
  have hp' : 0 < s := by linarith
  unfold allowance
  positivity

theorem adjust {s b d p : ℝ} (hs : 2 < s) (hb : b ≤ s+1)
    (_hd : 0 < d) (hp : 0 < p) (he : d*((2*s+3)*p) = (s+1)*(s+2)) :
    (s+2)*((p+1)*b) ≤ ((s+2+d)*p)*(b+d) := by
  have hpos : 0 < s := by linarith
  have h1 : 0 ≤ s+2-d*p := by
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < 2*s+3)
    nlinarith only [he,sq_nonneg (s+2)]
  linarith only [he,mul_le_mul_of_nonneg_left hb h1,mul_nonneg hp.le (sq_nonneg d)]

theorem gap (hs : 2 < s) (h : safe s (m+1)) :
    omega2 ≤ (4+s+allowance s m)/16 := by
  let d := allowance s m
  let p := power s m
  have hd : 0 < d := allowance_pos hs m
  have hp : 0 < p := power_pos hs m
  have he : d*((2*s+3)*p) = (s+1)*(s+2) :=
    div_mul_cancel₀ _ (mul_pos (by linarith : 0 < 2*s+3) hp).ne'
  rw [add_assoc,omega2_le_iff_physPairs (show 2 < s+allowance s m by linarith only [hs,hd])]
  intro z hz
  have hr := rebase s d hz
  have h₁ := relative hs h hr
  change p * lin (inverse s) z.1 ≤ (p+1)*(z.2-d) at h₁
  have h₂ : (s+2+d)*lin (inverse (s+d)) z.1 ≤ (s+2)*lin (inverse s) z.1 := by
    apply lin_cmp (PhysPairs_positive _ _ hz)
    intro x
    unfold inverse
    rw [←mul_div_assoc,←mul_div_assoc,
      div_le_div_iff₀ (by linarith [x.property.2] : 0 < s+d-x.val)
        (by linarith [x.property.2] : 0 < s-x.val)]
    linarith only [mul_le_mul_of_nonneg_left x.property.1 hd.le]
  have h₃ := adjust hs (show z.2-d ≤ s+1 from budget s hr) hd hp he
  apply (mul_le_mul_iff_right₀ (mul_pos (show 0 < s+2+d by linarith) hp)).mp
  change (s+2+d)*p * lin (inverse (s+d)) z.1 ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ s+2 by linarith),
    mul_le_mul_of_nonneg_left h₂ hp.le,h₃]

end Clone2.Depth
