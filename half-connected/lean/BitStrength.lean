import BitEntropy

noncomputable section
open Real
namespace BitEntropy

/-- A label with just one extra edge is already expensive enough. -/
lemma next_gain {d : ℝ} (hd : 3 ≤ d) : 1/(7*d) ≤ gain d (d+1) := by
  have hp : 0 < d := by linarith
  have hp' : 0 < d+1 := by positivity
  have ht : 0 < d+(d+1) := by positivity
  have ha := log_le_sub_one_of_pos (show 0 < (d+(d+1))^2/(4*d*(d+1)) by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,
    log_mul (by positivity) hp'.ne',log_mul (by norm_num) hp.ne',
    show (4:ℝ) = 2^2 by norm_num,log_pow] at ha
  norm_num at ha
  have hb := log_le_sub_one_of_pos (show 0 < (d+(d+1))/(2*(d+1)) by positivity)
  rw [log_div ht.ne' (by positivity),log_mul (by norm_num) hp'.ne'] at hb
  have hc : 1/(7*d) ≤ -(d*((d+(d+1))^2/(4*d*(d+1))-1) + ((d+(d+1))/(2*(d+1))-1)) := by
    field_simp
    linarith
  unfold gain
  linarith only [hc,hb,mul_le_mul_of_nonneg_left ha hp.le]

lemma theta_price (r : ℕ) (hr : 1 ≤ r) :
    1/(7*((2:ℝ)^r-1)) ≤ theta (r+1)-theta r := by
  rcases eq_or_ne r 1 with rfl|h
  · have hh := log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ)^3/2^5)
    rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at hh
    norm_num at hh
    unfold theta
    rw [log_pow,log_pow]
    norm_num
    linarith
  rw [theta_step]
  have h' := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num)
    (show 2 ≤ r by omega)
  norm_num at h'
  simpa only [sub_add_cancel] using next_gain (d := 2^r-1) (by linarith)

lemma surplus {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 4*(x+y) ≤ 3*(w+(w+1))*(y-x)) :
    gain w (w+1)*(y-x) + (x+y)/(7*(w+(w+1))^2) ≤ gain x y := by
  have hw' : 0 < w+1 := by positivity
  have hv : 0 < w+(w+1) := by positivity
  let d := w+(w+1)
  let L := 2*log d-2*log 2-log w-log (w+1)
  have hl : 1/d^2 ≤ L := by
    have h := log_le_sub_one_of_pos (show 0 < 2^2*w*(w+1)/d^2 by unfold d; positivity)
    rw [log_div (by positivity) (by unfold d; positivity),log_pow,
      log_mul (by positivity) hw'.ne',log_mul (by norm_num) hw.ne',log_pow] at h
    norm_num at h
    have he : 2^2*w*(w+1)/d^2-1 = -(1/d^2) := by
      unfold d
      field_simp
      ring
    norm_num at he
    rw [he] at h
    unfold L
    rw [one_div]
    linarith only [h]
  have h₁ : (x+y)/3 ≤ d*(y-x)-(x+y) := by unfold d; linarith only [hs]
  have h₂ : (x+y)/(7*d^2) ≤ (d*(y-x)-(x+y))*L/2 := by
    calc
      _ ≤ (x+y)/3*(1/d^2)/2 := by
        unfold d
        field_simp
        linarith
      _ ≤ _ := by
        exact div_le_div_of_nonneg_right (mul_le_mul h₁ hl (by positivity)
          (by linarith only [h₁,hx,hy])) (by norm_num)
  apply le_trans _ (BitEntropy.compare hx hy hw hw')
  unfold L d at h₂
  unfold gain
  linarith only [h₂]

theorem bonus {j : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 4*(x+y) ≤ 3*((2:ℝ)^(j+1)-1)*(y-x)) :
    (theta (j+1)-theta j)*(y-x)+(x+y)/(7*((2:ℝ)^(j+1)-1)^2) ≤ gain x y := by
  rcases eq_or_ne j 0 with rfl|hj
  · norm_num at hs
    have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx',hy',gain]
  have hw : 0 < (2:ℝ)^j-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hj)
  have he : (2:ℝ)^(j+1)-1 = (2^j-1)+(2^j-1+1) := by rw [pow_succ]; ring
  rw [theta_step,he]
  rw [he] at hs
  simpa only [sub_add_cancel] using surplus hw hx hy hs

#print axioms theta_price
#print axioms bonus
end BitEntropy
