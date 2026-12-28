import BitEntropy
import Mathlib.Algebra.Order.Floor.Semiring

/-! Paying for the rounding to an integer number of bundles. The
continuous logarithmic estimate is used only on a nontrivial block. -/
noncomputable section
open Real
namespace BitEntropy

def line (d u : ℝ) (j : ℕ) := (u+j/d)*(d/(d+1))^j

lemma positive_line {d : ℝ} (hd : 0 < d) (u : ℝ) : ∃ k, 0 < line d u k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (-u*d)
  have h : 0 < u + (k:ℝ)/d := by linarith only [(lt_div_iff₀ hd).mpr hk]
  exact ⟨k,mul_pos h (pow_pos (by positivity) k)⟩

lemma log_two : 2/3 < log (2:ℝ) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 14/15)
  have h' := log_lt_log (by norm_num : (0:ℝ) < (15/14)^10)
    (by norm_num : (15/14:ℝ)^10 < 2)
  rw [log_div (by norm_num) (by norm_num)] at h
  rw [log_pow,log_div (by norm_num) (by norm_num)] at h'
  norm_num at h'
  linarith

lemma log_gap {d w : ℝ} (hd : 3 ≤ d) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    log (1+w/d) - w * (log (d+1) - log d) < log 2 / (2*(d+1)^2) := by
  have h₀ : 0 < d := by linarith
  have h₁ : 0 < d+1 := by positivity
  have h₂ : 0 < d+w := by positivity
  have h₃ := log_le_sub_one_of_pos (div_pos h₂ h₀)
  have h₄ := log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [log_div h₂.ne' h₀.ne'] at h₃
  rw [log_div h₂.ne' h₁.ne'] at h₄
  rw [show 1+w/d = (d+w)/d by field_simp,log_div h₂.ne' h₀.ne']
  calc
    _ ≤ (1-w)*((d+w)/d-1) + w*((d+w)/(d+1)-1) := by
      linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hw'),
        mul_le_mul_of_nonneg_left h₄ hw]
    _ = w*(1-w) / (d*(d+1)) := by field_simp; ring
    _ ≤ 1 / (3*(d+1)^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_right (show w*(1-w) ≤ 1/4 by nlinarith [sq_nonneg (w-1/2)])
        (show 0 ≤ 3*(d+1)^2 by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) h₁.le]
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_lt_mul_of_pos_right log_two (sq_pos_of_pos h₁)]

lemma round_count {d B C N Z w : ℝ} {j : ℕ} (hd : 3 ≤ d)
    (hc : 0 < C) (hn : 0 < N) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (he : d*B = (j+w)*C)
    (hz : C ≤ 2*(d+1)^2*Z)
    (h : d*(log (d+1)-log d)*B + log 2*Z ≤ C*(log N-log C)) :
    C*(1+w/d) < N*(d/(d+1))^j := by
  have h₀ : 0 < d := by linarith
  have h₁ : 0 < d+1 := by positivity
  have hp : 0 < d/(d+1) := by positivity
  have hs : 0 < 1+w/d := by positivity
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul hc.ne' hs.ne',
    log_mul hn.ne' (pow_pos hp _).ne',log_pow,log_div h₀.ne' h₁.ne']
  have hcost : C*(log 2 / (2*(d+1)^2)) ≤ log 2*Z := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ log 2 by linarith [log_two])]
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [h,hcost,mul_lt_mul_of_pos_left (log_gap hd hw hw') hc,
    congrArg (· * (log (d+1) - log d)) he]

lemma interpolate {d u B C N w : ℝ} {j : ℕ} (hd : 0 < d)
    (hc : 0 < C) (hw : 0 ≤ w) (hw' : w ≤ 1) (he : d*B = (j+w)*C)
    (h : C*(1+w/d) < N*(d/(d+1))^j) :
    ∃ k : ℕ, B+u*C < N*line d u k := by
  obtain ⟨k,h₁,h₂⟩ : ∃ k : ℕ, line d u j ≤ line d u k ∧ line d u (j+1) ≤ line d u k := by
    rcases le_total (line d u j) (line d u (j+1)) with h'|h'
    · exact ⟨j+1,h',le_rfl⟩
    · exact ⟨j,le_rfl,h'⟩
  obtain ⟨a,ha⟩ := positive_line hd u
  obtain ⟨k,h₁,h₂,hp⟩ : ∃ k : ℕ, line d u j ≤ line d u k ∧ line d u (j+1) ≤ line d u k ∧
      0 < line d u k := by
    rcases le_total (line d u k) (line d u a) with h'|h'
    · exact ⟨a,h₁.trans h',h₂.trans h',ha⟩
    · exact ⟨k,h₁,h₂,ha.trans_le h'⟩
  have hd' : 0 < d+1 := by positivity
  have h₃ : (B+u*C)*(d/(d+1))^j =
      C*((1-w)*line d u j + w*((d+1)/d)*line d u (j+1)) := by
    have hb : B = (j+w)*C / d := (eq_div_iff hd.ne').mpr (by linarith only [he])
    rw [hb]
    unfold line
    rw [pow_succ]
    push_cast
    field_simp
    ring
  refine ⟨k,?_⟩
  apply lt_of_mul_lt_mul_right _ (pow_pos (div_pos hd hd') j).le
  rw [h₃]
  calc
    _ ≤ C*((1-w)*line d u k + w*((d+1)/d)*line d u k) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hw'))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))) hc.le
    _ = C*(1+w/d)*line d u k := by field_simp; ring
    _ < _ := by linarith only [mul_lt_mul_of_pos_right h hp]

theorem rounded {d u B C N Z : ℝ} (hd : 3 ≤ d)
    (hb : 0 ≤ B) (hc : 0 < C) (hn : 0 < N)
    (hz : C ≤ 2*(d+1)^2*Z)
    (h : d*(log (d+1)-log d)*B + log 2*Z ≤ C*(log N-log C)) :
    ∃ k : ℕ, B+u*C < N*line d u k := by
  have hd' : 0 < d := by linarith
  let x := d*B/C
  let j := ⌊x⌋₊
  have hw : 0 ≤ x-j := sub_nonneg.mpr (Nat.floor_le (by unfold x; positivity))
  have hw' : x-j ≤ 1 := by have h' : x < (j:ℝ)+1 := Nat.lt_floor_add_one x; linarith
  have he : d*B = (j+(x-j))*C := by
    rw [add_sub_cancel]; unfold x; rw [div_mul_cancel₀ _ hc.ne']
  exact interpolate hd' hc hw hw' he (round_count hd hc hn hw hw' he hz h)

#print axioms rounded
end BitEntropy
