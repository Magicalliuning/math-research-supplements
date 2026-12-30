import LedgerStep

/-! An elementary entropy estimate for the up-set of connected states. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

lemma bit_entropy {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    - (x+y) * log ((x+y)/2) + x*log x + y*log y ≤ (y-x)*log 2 := by
  rcases (hx.trans hxy).eq_or_lt with rfl|hy
  · have : x=0 := by linarith
    simp [this]
  have hp := add_pos_of_nonneg_of_pos hx hy
  rw [log_div hp.ne' (by norm_num)]
  rcases hx.eq_or_lt with rfl|hx
  · simp
    linarith
  have h := log_le_log (show 0 < (2:ℝ)^2*x*y by positivity)
    (show (2:ℝ)^2*x*y ≤ (x+y)^2 by nlinarith [sq_nonneg (x-y)])
  rw [log_mul (by positivity) hy.ne',log_mul (by positivity) hx.ne',log_pow,log_pow] at h
  norm_num at h
  linarith only [mul_le_mul_of_nonneg_left h hx.le,
    mul_le_mul_of_nonneg_left (log_le_log hy (le_add_of_nonneg_left hx.le)) (sub_nonneg.mpr hxy)]

variable {n : ℕ}

lemma split_info {R : Edges n} (W : Edges n) {e : Sym2 (Fin n)} (he : e ∈ R) :
    influence (R.erase e) W + influence (R.erase e) (insert e W) =
      2*influence R W + 2*jump R W (level components 1) e := by
  unfold influence
  linarith only [split_total W (level components 1) he]

theorem cube_entropy (s : Fin n) (R W : Edges n) :
    -conn R W * log (conn R W) ≤ influence R W * log 2 := by
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · simp only [conn,base,level,mark,influence,total,sum_empty]
      split <;> simp
    have h := FairCube.split W (level components 1) he
    have hm : conn (R.erase e) (insert e W) - conn (R.erase e) W =
        -2*jump R W (level components 1) e := by
      rw [jump,← forced W _ he]
      unfold conn
      linarith only [h]
    have hx : 0 ≤ conn (R.erase e) W := (mark_bounds _ _ _).1
    have hxy := sub_nonneg.mp (hm.symm ▸ (show
       0 ≤ -2*jump R W (level components 1) e by
          linarith only [((region_law s).layer_jump 1 W he).1]) :
          0 ≤ conn (R.erase e) (insert e W) - conn (R.erase e) W)
    have hb := bit_entropy hx hxy
    change conn _ _ + conn _ _ = 2*conn R W at h
    rw [h,mul_div_cancel_left₀ _ (by norm_num),hm] at hb
    linarith only [hb,ih _ (erase_ssubset he) W,ih _ (erase_ssubset he) (insert e W),
      congrArg (· * log 2) (split_info W he)]

#print axioms cube_entropy

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
