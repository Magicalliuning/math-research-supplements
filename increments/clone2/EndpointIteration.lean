import EndpointBounds
/-! A Chebyshev iteration for the two-projection comparison, with no spectral
or dimension hypotheses beyond the Hilbert space assumptions. -/
noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- x ↦ x − 2 D P D x, a self-adjoint contraction. -/
def twist (P D : Projector E) : E →ₗ[ℝ] E :=
  LinearMap.id - (2 : ℝ) • D.f.comp (P.f.comp D.f)

theorem twist_eq (P D : Projector E) (x : E) :
    twist P D x = x - (2:ℝ) • D.f (P.f (D.f x)) := rfl

theorem twist_symm (P D : Projector E) (x y : E) :
    ⟪twist P D x,y⟫ = ⟪x,twist P D y⟫ := by
  rw [twist_eq,twist_eq,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,D.symm,P.symm,D.symm]

theorem twist_bound (P D : Projector E) (x : E) : en (twist P D x) ≤ en x := by
  rw [twist_eq,diff,scale,real_inner_smul_right,← D.symm,real_inner_comm,orth]
  linarith only [contract D (P.f (D.f x))]

def cheb (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => b
  | n+2 => 2*b*cheb b (n+1)-cheb b n

theorem grows {b : ℝ} (hb : 1 < b) (n : ℕ) :
    0 < cheb b n ∧ b * cheb b n ≤ cheb b (n+1) := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    have h : cheb b n < b * cheb b n := lt_mul_of_one_lt_left ih.1 hb
    have h1 := h.trans_le ih.2
    have h2 := ih.1.trans h1
    refine ⟨h2,?_⟩
    rw [show cheb b (n+2) = 2*b*cheb b (n+1)-cheb b n by rw [cheb]]
    linarith only [h1,lt_mul_of_one_lt_left h2 hb]

theorem grows_pow {b : ℝ} (hb : 1 < b) (n : ℕ) : b^n ≤ cheb b n := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (grows hb n).2

/-- T_n(K)x and U_{n-1}(K)x in a coupled recurrence. -/
def wave (K : E →ₗ[ℝ] E) (x : E) : ℕ → E × E
  | 0 => (x,0)
  | n+1 =>
    let z := wave K x n
    let y := z.1 + K z.2
    (K y - z.2, y)

theorem wave_one (K : E →ₗ[ℝ] E) (x : E) : (wave K x 1).1 = K x := by
  simp [wave]

theorem wave_next (K : E →ₗ[ℝ] E) (x : E) (n : ℕ) :
    (wave K x (n+2)).1 = (2:ℝ) • K (wave K x (n+1)).1 - (wave K x n).1 := by
  simp only [wave,map_add,map_sub,two_smul]
  abel

theorem wave_conserved (K : E →ₗ[ℝ] E) (hs : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫)
    (x : E) (n : ℕ) : en (wave K x n).1 + en (wave K x n).2 -
      en (K (wave K x n).2) = en x := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    let a := (wave K x n).1
    let b := (wave K x n).2
    let y := a + K b
    change en (K y-b)+en y-en (K y) = en x
    have eq : y-K b = a := add_sub_cancel_right _ _
    have eq' := diff y (K b)
    rw [eq] at eq'
    rw [diff,hs]
    change en a + en b - en (K b) = en x at ih
    linarith only [eq',ih]

theorem wave_bound (P D : Projector E) (x : E) (n : ℕ) :
    en (wave (twist P D) x n).1 ≤ en x := by
  linarith only [wave_conserved _ (twist_symm P D) x n,
    twist_bound P D (wave (twist P D) x n).2]

end Clone2.Bounds
