import FrontierBound
import DegenerateBound

/-! Supporting lines in degree space via the successive ratios of
1 - 2^(-d). The graph does not need a specified coloring. -/
namespace OMA.S_half_connected_spanning_subgraphs.Frontier
open SimpleGraph Finset Tune Degenerate
open scoped Classical
variable {n D d : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def slope (D : ℕ) := keep (D+1)/keep D

lemma positive (h : 1 ≤ D) : 0 < keep D := by
  have hw := step_mono h
  have hu : step 1=1/2 := by norm_num [step]
  unfold keep;linarith

lemma slope_ge_one (h : 1 ≤ D) : 1 ≤ slope D := by
  unfold slope
  rw [le_div_iff₀ (positive h),one_mul]
  exact sub_le_sub_left (step_mono (Nat.le_succ D)) _

lemma compare (d D : ℕ) :
    keep (d+1)*keep D - keep d*keep (D+1) = (step d-step D)/2 := by
  unfold keep
  rw [step_succ,step_succ]
  ring

lemma majorant (hD : 1 ≤ D) (d : ℕ) :
    keep d * slope D ^ D ≤ keep D * slope D ^ d := by
  have hr : 0 < slope D := lt_of_lt_of_le zero_lt_one (slope_ge_one hD)
  have hd := positive hD
  have he : slope D * keep D=keep (D+1) := div_mul_cancel₀ _ hd.ne'
  rcases le_total D d with h|h
  · induction d,h using Nat.le_induction with
    | base => exact le_rfl
    | succ d hd' ih =>
      have hs : keep (d+1) ≤ keep d*slope D := by
        apply le_of_mul_le_mul_right _ hd
        rw [mul_assoc,he]
        linarith only [Frontier.compare d D,step_mono hd']
      rw [pow_succ (slope D) d,← mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih hr.le)
      rw [mul_right_comm (keep d)]
      exact mul_le_mul_of_nonneg_right hs (pow_nonneg hr.le _)
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction q generalizing d with
  | zero => rw [Nat.add_zero] at hq;rw [hq]
  | succ q ih =>
    have hs : keep d*slope D ≤ keep (d+1) := by
      apply le_of_mul_le_mul_right _ hd
      rw [mul_assoc,he]
      linarith only [Frontier.compare d D,step_mono (show d ≤ D by omega)]
    have ht := ih (d+1) (by omega)
    rw [pow_succ (slope D) d,← mul_assoc] at ht
    apply le_of_mul_le_mul_right _ hr
    apply le_trans _ ht
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hs (pow_nonneg hr.le _)

theorem tangent (hD : 1 ≤ D) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    load G S * slope D ^ (D*S.card) ≤
      keep D ^ S.card * slope D ^ (∑ i ∈ S, G.degree i) := by
  have hr : 0 ≤ slope D := zero_le_one.trans (slope_ge_one hD)
  have he := prod_le_prod (s:=S)
    (fun i _ => mul_nonneg (keep_ge (G.degree i)) (pow_nonneg hr D))
    (fun i _ => majorant hD (G.degree i))
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    prod_pow_eq_pow_sum,← pow_mul] at he
  exact he

theorem average (hD : 1 ≤ D) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ∑ i ∈ S, G.degree i ≤ D*S.card) :
    load G S ≤ keep D ^ S.card := by
  have hs : 0<slope D := zero_lt_one.trans_le (slope_ge_one hD)
  apply le_of_mul_le_mul_right _ (pow_pos hs (D*S.card))
  exact (tangent hD G S).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (slope_ge_one hD) h) (pow_nonneg (keep_ge D) _))

lemma sum_degrees (G : SimpleGraph (Fin n)) :
    ∑ i, G.degree i=2*G.edgeSet.ncard := by
  rw [sum_degrees_eq_twice_card_edges,edgeFinset_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

lemma except_max (hn : 0<n) (havg : 2*G.edgeSet.ncard ≤ D*n) :
    ∃ v, (∑ w ∈ univ.erase v, G.degree w) ≤ D*(univ.erase v).card := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun x => G.degree x) ⟨⟨0,hn⟩,mem_univ _⟩
  refine ⟨v,?_⟩
  rcases le_total (G.degree v) D with hd|hd
  · rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun i _ => (hv i (mem_univ _)).trans hd)
  have he := sum_erase_add univ (fun i => G.degree i) (mem_univ v)
  rw [sum_degrees] at he
  have hh : (univ.erase v).card+1=n := by
    rw [card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin]
  have hm := congrArg (fun t => D*t) hh
  rw [mul_add,mul_one] at hm
  omega

theorem average_half (hg : IsHalfConnected G) (hD : 1≤D)
    (havg : 2*G.edgeSet.ncard ≤ D*n) :
    (1/2:ℝ) ≤ keep D ^ (n-1) := by
  obtain ⟨v,hv⟩ := except_max (show 0<n from lt_of_lt_of_le (by decide : 0<2)
    (half_connected_two_le_order hg)) havg
  have h0 := (half_product hg v).trans (average hD G (univ.erase v) hv)
  simpa only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] using h0

theorem integer_average_half (hg : IsHalfConnected G) (hD : 1≤D)
    (havg : 2*G.edgeSet.ncard ≤ D*n) :
    (2^D)^(n-1) ≤ 2*(2^D-1)^(n-1) := by
  have hh := average_half hg hD havg
  have he : keep D = ((2:ℝ)^D-1)/2^D := by
    unfold keep step;rw [one_div_pow];field_simp
  rw [he,div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (2:ℝ)] at hh
  exact_mod_cast (show (((2^D)^(n-1):ℕ):ℝ) ≤
    ((2*(2^D-1)^(n-1):ℕ):ℝ) by
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,
        Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      exact hh)

#print axioms majorant
#print axioms tangent
#print axioms average_half
#print axioms integer_average_half
end OMA.S_half_connected_spanning_subgraphs.Frontier
