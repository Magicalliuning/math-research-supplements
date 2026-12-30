import LedgerShell

/-! Logarithmic estimate for the coding cost, without normalising a measure in Lean. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W : Edges n}

lemma log_line (j m : ℕ) {b : ℝ} (hb : 0 < b) :
    (1-j*log 2+log b) + log 2*m ≤ b/(2^j)*2^m := by
  have hh := log_le_sub_one_of_pos (show 0 < b/2^j*2^m by positivity)
  rw [log_mul (by positivity) (by positivity),log_div hb.ne' (by positivity),
    log_pow,log_pow] at hh
  linarith only [hh]

theorem priced {j : ℕ} {m : Edges n → ℕ} (hb : 0 < next R W)
    (hm : shell R W (fun X => 2^m X) ≤ 2^j) :
    log 2 * shell R W (fun X => (m X:ℝ)) ≤ next R W * (j * log 2 - log (next R W)) := by
  have hh : shell R W (fun X => (1-j*log 2+log (next R W)) + log 2*m X) ≤
      shell R W (fun X => next R W/(2^j)*2^m X) :=
    shell_mono (fun _ _ _ => log_line j _ hb)
  rw [shell_add,shell_const,shell_mul,shell_mul] at hh
  have ha := hh.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [div_mul_cancel₀ _ (by positivity)] at ha
  linarith only [ha]

lemma ratio_tangent {b c : ℝ} (hb : 0 < b) (hq : 4*b ≤ c) :
    b*(log c-log b) ≤ c/2 * log 2 := by
  have hc : 0 < c := by linarith
  have h := log_le_sub_one_of_pos (show 0 < c/(2^2*b) by positivity)
  rw [log_div hc.ne' (by positivity),log_mul (by positivity) hb.ne',log_pow] at h
  norm_num at h
  have ha := mul_le_mul_of_nonneg_right h hb.le
  rw [add_mul,sub_mul,show c/(4*b)*b=c/4 by field_simp] at ha
  linarith only [ha,mul_nonneg (sub_nonneg.mpr hq)
    (sub_nonneg.mpr (show 1/2 ≤ log 2 by linarith [BitEntropy.log_two]))]


theorem squeeze {b c k j Z : ℝ} (hb : 0 < b) (hq : 4*b ≤ c)
    (hc : -c*log c ≤ Z*log 2) (hz : log 2 * Z ≤ b*(j*log 2-log b))
    (hs : 2*k*c ≤ 15*Z) : (4*k-15)*c ≤ (4*k+30*j)*b := by
  have hp : 0 < c := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hh : (c-b)*Z ≤ b*c*j+c^2/2 := by
    apply le_of_mul_le_mul_left _ h2
    linarith only [mul_le_mul_of_nonneg_right hz hp.le,mul_le_mul_of_nonneg_left hc hb.le,
      mul_le_mul_of_nonneg_left (ratio_tangent hb hq) hp.le]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ c-b)]

#print axioms squeeze
#print axioms priced
#print axioms ratio_tangent

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
