import StarProduct

/-! A rigidity consequence for a putative consecutive half-count. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower

private theorem three_expense (t : ℝ) (ht : 4 ≤ t) :
    1 < (8*t-1)*((4*t-1)/(8*t-1)*(8*t-1)⁻¹ +
        ((2*t-1)/(4*t-1)*(8*t-1)⁻¹ + (t-1)/(2*t-1)*(16*t^2-1)⁻¹)) := by
  have hh : 0 < t := by linarith
  have h₁ : 0 < 8*t-1 := by linarith
  have h₂ : 0 < 4*t-1 := by linarith
  have h₃ : 0 < 2*t-1 := by linarith
  have h₄ : 0 < 16*t^2-1 := by nlinarith
  have h₅ : 0 < t*4-1 := by linarith
  have h₆ : 0 < t*2-1 := by linarith
  have h₇ : 0 < t^2*16-1 := by linarith
  field_simp
  linarith only [mul_nonneg (show 0 ≤ t^3 by positivity) (sub_nonneg.mpr ht),
    mul_nonneg hh.le (show 0 ≤ 144*t-29 by linarith)]

lemma three_prices (k j : ℕ) (hk : 2 ≤ k) (hj : 0 < j) (hj' : j ≤ 2*k+4) :
    1 < (2^(k+3)-1)*(coeff (k+2)*price (k+3) +
        (coeff (k+1)*price (k+3) + coeff k*price j)) := by
  let t := (2:ℝ)^k
  have ht : 4 ≤ t := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    norm_num at h
    exact h
  have hp : (16*t^2-1)⁻¹ ≤ price j := by
    unfold price
    apply inv_anti₀ (sub_pos.mpr (one_lt_pow₀ (by norm_num) hj.ne'))
    · have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj'
      rw [show 2*k+4 = k*2+4 by omega,pow_add,pow_mul] at hu
      unfold t
      linarith only [hu]
  have h₁ : (2:ℝ)^(k+3) = 8*t := by unfold t; rw [pow_add]; ring
  have h₂ : (2:ℝ)^(k+2) = 4*t := by unfold t; rw [pow_add]; ring
  have h₃ : (2:ℝ)^(k+1) = 2*t := by unfold t; rw [pow_succ]; ring
  rw [h₁,show price (k+3) = (8*t-1)⁻¹ by rw [price,h₁],coeff,coeff,coeff,
    h₁,h₂,h₃]
  apply lt_of_lt_of_le (three_expense t ht)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hp (div_nonneg (by change 0 ≤ t-1; linarith) (by linarith)))))
    (by linarith)

variable {n : ℕ} {G : Graph n} {u v w : Fin n}

/-- Put the two old vertices of degree d at the end of an insertion
order. Any other marked vertex must have old degree at least 2d-1. -/
theorem star_two_low (h : IsHalfConnected G) (L : List (Fin n))
    (hd : (u::v::w::L).Nodup)
    (hs : IsHalfConnected (addVertex G (u::v::w::L).toFinset))
    (hl : 2 ≤ L.length)
    (hu : val G u = L.length+3) (hv : val G v = L.length+3)
    (hw : 0 < val G w) :
    2*L.length + 5 ≤ val G w := by
  have hb := star_increment h _ hd hs
  simp only [increment,List.length_cons,hu,hv] at hb
  by_contra! hn
  have hx := three_prices L.length (val G w) hl hw (by omega)
  have hi := mul_nonneg (show (0:ℝ) ≤ 2^(L.length+3)-1 by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (increment_nonneg G L)
  linarith only [hi,hx,hb]

#print axioms three_prices
#print axioms star_two_low
end OMA.S_half_connected_spanning_subgraphs.CutFlower
