import Seventeen

/-!
# Reuse an integer Gram certificate for an arbitrary new magnitude vector
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
open QuquintCoarse QuquintAlignment OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1
namespace QuquintSOS
noncomputable section

def mProd (m : ℕ → ℝ) (l : List ℕ) := (l.map m).prod
def credit (m : ℕ → ℝ) (z : Term) :=
  (charge z:ℝ) * (mProd m z.1.1 * mProd m z.1.2)

def evaluateBound (m : ℕ → ℝ) (rs : List Block) :=
  ((collect (allTerms rs)).map (credit m)).sum

lemma normKey (p : ℕ → ℂ) (k : Key) :
    ‖eval p k‖ = mProd (fun x => ‖p x‖) k.1 * mProd (fun x => ‖p x‖) k.2 := by
  have he (l : List ℕ) : ‖prod p l‖ = mProd (fun x => ‖p x‖) l := by
    induction l with
    | nil => simp [prod,mProd]
    | cons x l ih =>
      change ‖p x * prod p l‖ = ‖p x‖ * mProd (fun a => ‖p a‖) l
      rw [norm_mul,ih]
  rw [eval,norm_mul,norm_star,he,he]

lemma pointBound (p : ℕ → ℂ) (z : Term) :
    credit (fun i => ‖p i‖) z ≤ value p z := by
  rw [credit,← normKey p z.1,value,charge]
  split
  next h =>
    unfold eval
    rw [h,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,
      Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  next =>
    have hx := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (eval p z.1)) (abs_nonneg (z.2:ℝ))
    rw [← abs_mul] at hx
    push_cast
    rw [neg_mul]
    exact (abs_le.mp hx).1

theorem anyWeights (p : ℕ → ℂ) (rs : List Block) :
    evaluateBound (fun i => ‖p i‖) rs ≤ 1000000 * (rs.map (collectedPower p)).sum := by
  have h : evaluateBound (fun i => ‖p i‖) rs ≤ cost p (collect (allTerms rs)) :=
    List.sum_le_sum fun z _ => pointBound p z
  rw [collect_eval] at h
  apply h.trans
  clear h
  unfold allTerms
  induction rs with
  | nil => simp [cost]
  | cons r rs ih =>
    unfold cost at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add]
    rw [collectedPower,← mul_assoc]
    exact add_le_add (blockBound p r) ih

theorem unnormalized (ξ : F2 → ℂ) :
    evaluateBound (fun i => ‖ξ (loc i)‖) rows ≤
      1000000 * (291^4 * off (phased ξ)) := by
  have he := anyWeights (ξ ∘ loc) rows
  rw [account ξ _ rows_ok] at he
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cut _ _ nodup inside) (by norm_num)) (by norm_num))

def lowerEnergy (m : F2 → ℝ) :=
  evaluateBound (fun i => m (loc i) / ‖plus (loc i)‖) rows / (1000000 * 291^4)

theorem supported (ψ : F2 → ℂ) (support : ∀ x, plus x = 0 → ψ x = 0) :
    lowerEnergy (fun x => ‖ψ x‖) ≤ off ψ := by
  let ξ := fun x => ψ x / plus x
  have he : phased ξ = ψ := by
    funext x
    by_cases h : plus x = 0
    · simp [phased,h,support x h]
    · exact mul_div_cancel₀ _ h
  have h := unnormalized ξ
  rw [he] at h
  simp only [ξ, norm_div] at h
  unfold lowerEnergy
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1000000 * 291^4)).mpr
  linarith only [h]

theorem weighted (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (support : ∀ x, plus x = 0 → ψ x = 0) :
    (C ψ 0)^2 + 2 * (∑ u ∈ S, C ψ u ^ 2) + lowerEnergy (fun x => ‖ψ x‖) ≤ purity ψ := by
  have h : purity ψ = (C ψ 0)^2 + 2 * (∑ u ∈ S, C ψ u ^ 2) + off ψ :=
    (proof_H1 ψ hn).2
  rw [h]
  exact add_le_add le_rfl (supported ψ support)
end
end QuquintSOS
