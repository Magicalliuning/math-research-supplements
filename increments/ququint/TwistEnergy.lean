import ThirtyBipartitionsProof

/-!
# Direct extraction of the controlled-phase variance from the R2 off-axis energy
Liuning Peng (@Magicalliuning) with OpenAI Codex, 30 December 2026.
Uses the coordinates of ThirtyBipartitionsProof and the fourth-moment row formula.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
  QuquintBipartite QuquintThirtyBipartitions QuquintAlignment
open private QuquintThirtyBipartitions.sum_weylPow_v
  QuquintThirtyBipartitions.vPlaneFun QuquintThirtyBipartitions.vPlaneEquiv
  QuquintThirtyBipartitions.nzLineEquiv QuquintThirtyBipartitions.sum_subtype_ne_zero
  from ThirtyBipartitionsProof
namespace QuquintTwist
noncomputable section

abbrev T := {t : ZMod 5 // t ≠ 0}

def err (ψ : F2 → ℂ) (u v : F2) := weylPow ψ (u,v) - C ψ u

def dataRow (ψ : F2 → ℂ) (i : Fin 6) (s : ZMod 5) (t : T) (k : ZMod 5) :=
  err ψ (t.val • eVec i) (QuquintThirtyBipartitions.vPlaneFun i t.val (k,s))

def jump (ψ : F2 → ℂ) (i : Fin 6) (s : ZMod 5) :=
  bipartPurity ψ i s - (lineMarg ψ i + axisMarg ψ i - ipr ψ)

def rest (ψ : F2 → ℂ) :=
  (1/25 : ℝ) * ∑ i, ∑ s, ∑ t, ∑ k, (dataRow ψ i s t k - jump ψ i s / 4) ^ 2

lemma row (ψ : F2 → ℂ) (u : F2) :
    ∑ v, err ψ u v ^ 2 = 25 * ∑ w ∈ S, ‖G ψ u w‖ ^ 2 := by
  have hs : ∑ v, weylPow ψ (u,v) = 25 * C ψ u := QuquintThirtyBipartitions.sum_weylPow_v ψ u
  have he (v : F2) : err ψ u v ^ 2 = (power ψ u v - 1/25)^2 +
      (2/25 - 2*C ψ u) * weylPow ψ (u,v) + (C ψ u ^ 2 - 1/625) := by
    change (power ψ u v - C ψ u)^2 = _ + (2/25 - 2*C ψ u) * power ψ u v + _
    ring
  have ht := QuquintHalf.rowFormula ψ u
  unfold QuquintHalf.row at ht
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,hs,ht,sum_const,card_univ,
    show Fintype.card F2 = 25 by simp [F2,ZMod.card],nsmul_eq_mul]
  ring

lemma reorder (ψ : F2 → ℂ) :
    25 * off ψ = ∑ i, ∑ s, ∑ t, ∑ k, dataRow ψ i s t k ^ 2 := by
  have h : 25 * off ψ = ∑ u ∈ S, ∑ v, err ψ u v ^ 2 := by
    unfold off
    rw [mul_sum]
    exact sum_congr rfl fun u _ => (row ψ u).symm
  rw [h]
  unfold S dataRow
  rw [← QuquintThirtyBipartitions.sum_subtype_ne_zero (fun u : F2 => ∑ v, err ψ u v ^ 2),
      ← Equiv.sum_comp QuquintThirtyBipartitions.nzLineEquiv,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs =>
    rw [sum_comm, ← Fintype.sum_prod_type
      (fun p : ZMod 5 × ZMod 5 => err ψ (t.val • eVec i) (QuquintThirtyBipartitions.vPlaneFun i t.val p) ^ 2)]
  exact (Equiv.sum_comp (QuquintThirtyBipartitions.vPlaneEquiv i t.property)
    (fun v => err ψ (t.val • eVec i) v ^ 2)).symm

lemma jump_sum (ψ : F2 → ℂ) (i : Fin 6) : ∑ s, jump ψ i s = 0 := by
  unfold jump
  rw [sum_sub_distrib,sum_bipartPurity_line,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

lemma block (ψ : F2 → ℂ) (i : Fin 6) (s : ZMod 5) :
    ∑ t, ∑ k, dataRow ψ i s t k =
      5 * jump ψ i s + 5 * (lineMarg ψ i - ipr ψ - ∑ t : T, C ψ (t.val • eVec i)) := by
  unfold dataRow err jump
  simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum]
  have h := bipartPurity_eq_weyl_sum ψ i s
  norm_num
  linarith only [h]

lemma split (ψ : F2 → ℂ) (i : Fin 6) :
    ∑ s, ∑ t, ∑ k, (dataRow ψ i s t k - jump ψ i s / 4) ^ 2 =
      (∑ s, ∑ t, ∑ k, dataRow ψ i s t k ^ 2) - 5/4 * ∑ s, jump ψ i s ^ 2 := by
  let q := (5/2 : ℝ) * (lineMarg ψ i - ipr ψ - ∑ t : T, C ψ (t.val • eVec i))
  have h (s : ZMod 5) : (∑ t, ∑ k, (dataRow ψ i s t k - jump ψ i s / 4) ^ 2) =
      (∑ t, ∑ k, dataRow ψ i s t k ^ 2) - 5/4 * jump ψ i s ^ 2 - q * jump ψ i s := by
    have e (t k) : (dataRow ψ i s t k - jump ψ i s / 4)^2 =
        dataRow ψ i s t k ^ 2 - (jump ψ i s / 2) * dataRow ψ i s t k +
          jump ψ i s ^ 2 / 16 := by ring
    have ht : Fintype.card T = 4 := by decide
    simp only [e,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,card_univ,
      ZMod.card,ht,block]
    unfold q
    ring
  simp_rw [h]
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,jump_sum,mul_zero,sub_zero]

/-- Exact, independent of normalization or of a small-error assumption. -/
theorem energy (ψ : F2 → ℂ) : off ψ = twistVar ψ + rest ψ := by
  have h := reorder ψ
  unfold rest
  simp_rw [split]
  rw [sum_sub_distrib,← mul_sum,← h]
  unfold twistVar jump
  ring

theorem twist_le_off (ψ : F2 → ℂ) : twistVar ψ ≤ off ψ := by
  rw [energy]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _))

theorem certificate (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    49 / 625 ≤ purity ψ ↔
      13 / 12 * (C ψ 0 - 1 / 25) * (37 / 325 - C ψ 0) - V ψ - twistVar ψ ≤ rest ψ := by
  have he : purity ψ = 49/625 + (off ψ + V ψ -
    13/12 * (C ψ 0-1/25) * (37/325-C ψ 0)) := QuquintGlobal.formula ψ hn
  rw [energy] at he
  constructor <;> intro hi <;> linarith only [hi, he]

end
end QuquintTwist
#print axioms QuquintTwist.row
#print axioms QuquintTwist.reorder
#print axioms QuquintTwist.split
#print axioms QuquintTwist.energy
#print axioms QuquintTwist.twist_le_off
#print axioms QuquintTwist.certificate
