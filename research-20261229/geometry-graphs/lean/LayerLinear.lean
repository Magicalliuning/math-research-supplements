import LayerInfluence
import LayerTail

/-! A dimension-free linear isoperimetric inequality in the number of
components.  We do not assume a lower bound on the reliability. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n T : ℕ} {R W : Edges n} {G : Graph n}

lemma layer_pick (s : Fin n) (W : Edges n) (hn : R.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    ∃ e ∈ R, (jump R W (level components t) e)^2 +
      cost T (R.card-1) (fee t)*avg R W (strip components t) ≤
      cost T R.card (fee t)*avg R W (strip components t) := by
  obtain ⟨e,he,hmin⟩ := exists_min_image R (fun e => -jump R W (level components t) e) hn
  have hj := (region_law s).layer_jump t W he
  have ha := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,sum_neg_distrib] at ha
  have hb := sum_le_sum fun a ha => pow_le_pow_left₀ hj.1 (hmin a ha) 2
  simp only [sum_const,nsmul_eq_mul,neg_sq] at hb
  have hc := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hj.1) ha 2
  rw [mul_pow,neg_sq,neg_sq] at hc
  have hd := layer_cost_step hT (card_pos.mpr hn) (fee_pos ht).le hj.1 hj.2.1
    (by rw [neg_sq]; exact hb.trans (level_bessel R W components t).2)
    (by rw [neg_sq]; exact hc.trans (layer_uniform s W R ht))
  rw [neg_sq] at hd
  exact ⟨e,he,hd⟩

lemma layer_var (s : Fin n) (W R : Edges n) {t : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    variance R W (level components t) ≤ cost T R.card (fee t)*avg R W (strip components t) := by
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|hn
    · simp [variance]
    obtain ⟨e,he,h₁⟩ := layer_pick s W hn ht hT
    have h₂ := add_le_add (ih _ (erase_ssubset he) W) (ih _ (erase_ssubset he) (insert e W))
    rw [card_erase_of_mem he,← mul_add,FairCube.split W (strip components t) he] at h₂
    linarith only [h₁,h₂,split_var W (level components t) he]

theorem layer_linear (s : Fin n) (W R : Edges n) {t : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    let F := avg R W (level components t)
    F*(1-F) ≤ (sqrt T + 2*fee t/sqrt T)*avg R W (strip components t) := by
  have hh := (layer_var s W R ht hT).trans (mul_le_mul_of_nonneg_right
    (cost_limit T R.card (fee_pos ht).le) (mark_bounds R W _).1)
  unfold level at hh ⊢
  rw [var_mark] at hh
  exact hh

theorem reliability_linear (G : Graph n) (s : Fin n) :
    let c := (connectingCount G:ℝ) / 2^G.edgeSet.ncard
    c*(1-c) ≤ 11776 * (((allTwo G s).ncard:ℝ) / 2^G.edgeSet.ncard) := by
  have hh := layer_linear s ∅ G.edgeSet.toFinset (by norm_num : (0:ℝ) ≤ 1)
    (by decide : 0 < 6144^2)
  dsimp only at hh
  rw [one_prob G s,two_prob G s,Nat.cast_pow,sqrt_sq (by positivity)] at hh
  norm_num [fee] at hh
  exact hh

theorem half_linear (hh : IsHalfConnected G) (s : Fin n) :
    2^G.edgeSet.ncard ≤ 47104 * (allTwo G s).ncard := by
  have ha := reliability_linear G s
  have he := half_prob hh s
  rw [one_prob G s] at he
  dsimp only at ha
  rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)] at ha
  have hb : (2:ℝ)^G.edgeSet.ncard ≤ 47104 * ((allTwo G s).ncard:ℝ) := by
    linarith only [ha]
  exact_mod_cast hb

#print axioms layer_linear
#print axioms reliability_linear
#print axioms half_linear
end OMA.S_half_connected_spanning_subgraphs.CutFlower
