import LayerCost

/-! Average both restrictions over all free bits. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {R W : Edges n}

theorem layer_influence (s : Fin n) (W R : Edges n) {t : ℝ} (ht : 0 ≤ t) :
    total R W (level components t) ^ 2 ≤
      fee t * sqrt (8*components W) * avg R W (strip components t) := by
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    have hd := fee_pos ht
    have hb : 0 ≤ avg R W (strip components t) := (mark_bounds R W _).1
    rcases le_or_gt (∑ e ∈ R, drop components W e) (8*components W) with hl|hl
    · exact (thin_fee s W R ht hl).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) hd.le) hb)
    have hk := (region_law s).unit W
    have hm : 1 < (R.card:ℝ) := by linarith only [hk,hl,(region_law s).total_drop R W]
    rcases hb.eq_or_lt with hb|hb
    · obtain ⟨hz,hi,_⟩ := (region_law s).layer_bound drop_values t R W
      rw [← hb] at hi ⊢
      rw [show total R W (level components t) = 0 by linarith only [hz,hi]]
      simp
    apply fee_finish hm (by linarith only [hk]) hd.le hb
    intro u
    have ha (e) (he : e ∈ R) :=
      fee_combine (u := u) (by linarith only [hk] : 0 ≤ components W)
        (by linarith only [(region_law s).unit (insert e W)] : 0 ≤ components (insert e W))
        hd.le (mark_bounds _ _ _).1 (mark_bounds _ _ _).1
        (ih _ (erase_ssubset he) W) (ih _ (erase_ssubset he) (insert e W))
        (FairCube.split W (strip components t) he)
    have hh := sum_le_sum ha
    unfold drop at hl
    rw [← mul_sum,← mul_sum,all_totals,sum_add_distrib,← mul_sum,sum_sub_distrib,
      ← mul_sum,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hl.le hd.le]

theorem layer_uniform (s : Fin n) (W R : Edges n) {t : ℝ} (ht : 0 ≤ t) :
    total R W (level components t) ^ 2 ≤
      fee t * sqrt R.card * avg R W (strip components t) := by
  have hd := fee_pos ht
  have hb : 0 ≤ avg R W (strip components t) := (mark_bounds R W _).1
  have hl := (region_law s).total_drop R W
  rcases le_or_gt (∑ e ∈ R, drop components W e) (8*components W) with he|he
  · exact (thin_fee s W R ht he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) hd.le) hb)
  exact (layer_influence s W R ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (he.le.trans hl)) hd.le) hb)

#print axioms layer_influence
#print axioms layer_uniform
end OMA.S_half_connected_spanning_subgraphs.CutFlower
