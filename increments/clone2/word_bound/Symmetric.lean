import word_bound.Orbit

/-! Products of independent Pauli words with different boundary labels.
The constants for a single moment agree with the overlap estimate of
N. Abdul-Hadi, Residual bounds, section 3. -/
noncomputable section
namespace Clone2.SOS.WordBound
open Matrix Clone2.Physical
open scoped ComplexOrder BigOperators InnerProductSpace

def low (i : Fin 4) : Fin 16 := ⟨i.val,by omega⟩
def high (i : Fin 4) : Fin 16 := ⟨4*i.val,by omega⟩

def masks (x y : Fin 4) {N : ℕ} (m : Fin N → Fin 16) :=
  (∀ i, (m i).val &&& allowedA x = (m i).val) ∧
    (∀ i j, i ≠ j → ((m i).val ^^^ (m j).val) &&& allowedB y ≠ 0)

theorem mask03 : masks 0 3 (fun i : Fin 16 => i) := by
  unfold masks
  decide +kernel
theorem mask01 : masks 0 1 low := by unfold masks; decide +kernel
theorem mask12 : masks 1 2 high := by unfold masks; decide +kernel
theorem maskSame (x : Fin 4) : masks x x (fun _ : Fin 1 => 0) := by
  fin_cases x <;> unfold masks <;> decide +kernel

private theorem copy_norm {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) :
    ‖gVec (copySwapU U) (copySwapV V) (copySwapPsi ψ) x‖ ^ 2 = ‖gVec U V ψ (swapFin4 x)‖ ^ 2 := by
  rw [← rawMom_diag_eq_norm_sq, ← rawMom_diag_eq_norm_sq, rawMom_copySwap]; rfl

private theorem player_norm {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) :
    ‖gVec (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x‖ ^ 2 = ‖gVec U V ψ (pswapFin4 x)‖ ^ 2 := by
  rw [← rawMom_diag_eq_norm_sq, ← rawMom_diag_eq_norm_sq, rawMom_playerSwap]
  simp [chargeW, sign16_zero_left, playerSwapW]

variable {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
  {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
  (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
  (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)

def mass (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) : ℝ :=
  match x with
  | 0 | 3 => symMom U V ψ 0 0 [] []
  | _ => symMom U V ψ 1 1 [] []

private theorem mass_formula (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) :
    4 * mass U V ψ x =
      ‖gVec U V ψ x‖ ^ 2 + ‖gVec U V ψ (swapFin4 x)‖ ^ 2 +
      ‖gVec U V ψ (pswapFin4 x)‖ ^ 2 + ‖gVec U V ψ (pswapFin4 (swapFin4 x))‖ ^ 2 := by
  fin_cases x <;> dsimp [mass,swapFin4,pswapFin4] <;>
    simp only [symMom_00_eq,symMom_11_eq] <;> ring

include hU hV

theorem young_raw (ψ : EuclideanSpace ℂ (Idx dA dB)) {x y : Fin 4}
    {N : ℕ} {m : Fin N → Fin 16} (hm : masks x y m)
    {r : ℝ} (hr : 0 < r) (hN : (N : ℝ) = r^2)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : List ℕ) :
    (2*r*u*v)*|rawMom U V ψ x y a b| ≤
      u^2 * ‖gVec U V ψ x‖ ^ 2 + v^2 * ‖gVec U V ψ y‖ ^ 2 := by
  have h := multiplier hU hV ψ x y a b m r hr hN hm.1 hm.2
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hu hv),
    sq_nonneg (u*‖gVec U V ψ x‖-v*‖gVec U V ψ y‖)]

theorem young_v4 (ψ : EuclideanSpace ℂ (Idx dA dB)) {x y : Fin 4}
    {N : ℕ} {m : Fin N → Fin 16} (hm : masks x y m)
    {r : ℝ} (hr : 0 < r) (hN : (N : ℝ) = r^2)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : List ℕ) :
    (2*r*u*v)*|v4Mom U V ψ x y a b| ≤
      u^2 * mass U V ψ x + v^2 * mass U V ψ y := by
  have h₁ := young_raw hU hV ψ hm hr hN hu hv a b
  have h₂ := young_raw (copySwapU_unitary hU) (copySwapV_unitary hV)
    (copySwapPsi ψ) hm hr hN hu hv a b
  have h₃ := young_raw (playerSwapU_unitary hV) (playerSwapV_unitary hU)
    (playerSwapPsi ψ) hm hr hN hu hv a b
  have h₄ := young_raw (copySwapU_unitary (playerSwapU_unitary hV))
    (copySwapV_unitary (playerSwapV_unitary hU)) (copySwapPsi (playerSwapPsi ψ))
    hm hr hN hu hv a b
  simp only [copy_norm,player_norm] at h₂ h₃ h₄
  have tri (A B C D : ℝ) : |A+B+C+D| ≤ |A|+|B|+|C|+|D| := by
    linarith only [abs_add_le A B,abs_add_le (A+B) C,abs_add_le (A+B+C) D]
  unfold v4Mom
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (tri _ _ _ _) (by positivity))
  linarith only [h₁,h₂,h₃,h₄,congrArg (u^2 * ·) (mass_formula (U:=U) (V:=V) ψ x),
    congrArg (v^2 * ·) (mass_formula (U:=U) (V:=V) ψ y)]

theorem young_sym (ψ : EuclideanSpace ℂ (Idx dA dB)) {x y : Fin 4}
    {N : ℕ} {m : Fin N → Fin 16} (hm : masks x y m)
    {r : ℝ} (hr : 0 < r) (hN : (N : ℝ) = r^2)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : List ℕ) :
    (2*r*u*v)*|symMom U V ψ x y a b| ≤
      u^2 * mass U V ψ x + v^2 * mass U V ψ y := by
  let K := 2*r*u*v
  let L := u^2 * mass U V ψ x + v^2 * mass U V ψ y
  let f := fun p q => v4Mom U V ψ x y (relabelW p q a) (relabelW p q b)
  have h : K*|∑ p : Fin 6, ∑ q : Fin 6, f p q| ≤ ∑ _ : Fin 6, ∑ _ : Fin 6, L := by
    have hp : 0 ≤ K := by unfold K; positivity
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hp)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hp)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => young_v4 hU hV ψ hm hr hN hu hv _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  change K * |(1/36:ℝ) * ∑ p, ∑ q, f p q| ≤ L
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/36)]
  linarith only [h]

end Clone2.SOS.WordBound
