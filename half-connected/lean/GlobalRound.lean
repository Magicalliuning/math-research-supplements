import EntropyRound
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A second-order rounding estimate and the supporting line of the
integer envelope when all minimum cuts are edge-disjoint. -/
noncomputable section
open Real Set
namespace BitEntropy

private lemma log_convexified {d : ℝ} (hd : 0 < d) :
    ConvexOn ℝ (Ici d) (fun x : ℝ => log x + x^2/(2*d^2)) := by
  let f := fun x : ℝ => log x + x^2/(2*d^2)
  have h₁ {x : ℝ} (hx : 0 < x) :
      HasDerivAt f (x⁻¹ + x/d^2) x := by
    have hh := (hasDerivAt_log hx.ne').add
      (((hasDerivAt_id' x).fun_pow 2).div_const (2*d^2))
    norm_num at hh
    convert hh using 1 <;> first | rfl | field_simp
  have h₂ (x : ℝ) (hx : 0 < x) :
      HasDerivAt (deriv f) (-(1/x^2) + 1/d^2) x := by
    have he := ((hasDerivAt_id' x).inv hx.ne').add ((hasDerivAt_id' x).div_const (d^2))
    have he' : HasDerivAt (fun y : ℝ => y⁻¹ + y/d^2) (-(1/x^2) + 1/d^2) x := by
      convert he using 1 <;> first | rfl | (simp; ring)
    apply he'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (h₁ hy).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Ici d)
  · exact fun x hx => (h₁ (hd.trans_le hx)).differentiableAt.differentiableWithinAt
  · exact fun x hx => (h₂ x (hd.trans_le hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxd : d ≤ x := hx
    have hx' := hd.trans_le hxd
    change 0 ≤ deriv (deriv f) x
    rw [(h₂ x hx').deriv]
    have hl : 1/x^2 ≤ 1/d^2 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hd.le hxd _)
    linarith

lemma precise_gap {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    log (1+w/d) - w * (log (d+1) - log d) < 1 / (7*d^2) := by
  have h₁ := (log_convexified hd).2 (show d ∈ Ici d from mem_Ici.mpr le_rfl)
    (show d+1 ∈ Ici d from mem_Ici.mpr (le_add_of_nonneg_right zero_le_one))
    (sub_nonneg.mpr hw') hw (sub_add_cancel _ _)
  simp only [smul_eq_mul,show (1-w)*d+w*(d+1) = d+w by ring] at h₁
  rw [show 1+w/d = (d+w)/d by field_simp,log_div (by positivity) hd.ne']
  have h₂ : w*(1-w)/(2*d^2) < 1/(7*d^2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_right (show 7*(w*(1-w)) < 2 by
      nlinarith [sq_nonneg (2*w-1)]) (sq_pos_of_pos hd)]
  apply lt_of_le_of_lt _ h₂
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁]

theorem precise_round {d u B C N : ℝ} (hd : 0 < d)
    (hb : 0 ≤ B) (hc : 0 < C) (hn : 0 < N)
    (h : d*(log (d+1)-log d)*B + C/(7*d^2) ≤ C*(log N-log C)) :
    ∃ k : ℕ, B+u*C < N*line d u k := by
  let x := d*B/C
  let j := ⌊x⌋₊
  have hw : 0 ≤ x-j := sub_nonneg.mpr (Nat.floor_le (by unfold x; positivity))
  have hw' : x-j ≤ 1 := by have h' : x < (j:ℝ)+1 := Nat.lt_floor_add_one x; linarith
  have he : d*B = (j+(x-j))*C := by
    rw [add_sub_cancel]; unfold x; rw [div_mul_cancel₀ _ hc.ne']
  refine interpolate hd hc hw hw' he ?_
  have h₁ : 0 < d+1 := by positivity
  have hp : 0 < d/(d+1) := by positivity
  have hs : 0 < 1+(x-j)/d := by positivity
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul hc.ne' hs.ne',
    log_mul hn.ne' (pow_pos hp _).ne',log_pow,log_div hd.ne' h₁.ne']
  apply lt_of_mul_lt_mul_left _ hc.le
  rw [show C/(7*d^2)=C*(1/(7*d^2)) by ring] at h
  linarith only [h,mul_lt_mul_of_pos_left (precise_gap hd hw hw') hc,
    congrArg (· * (log (d+1) - log d)) he]

lemma near_integer {d u B C N : ℝ} {m : ℕ} (hd : 0 < d) (hn : 0 < N) (hpos : 0 ≤ C)
    (hc : C ≤ N*(d/(d+1))^m) (h : B+C ≤ (m:ℝ)/d*C+N*(d/(d+1))^m)
    (h' : d*B ≤ ((m:ℝ)+1)*C) : ∃ k : ℕ, B+u*C ≤ N*line d u k := by
  have hp : 0 < d/(d+1) := by positivity
  have he : B ≤ ((m:ℝ)+1)/d*C := by field_simp; linarith only [h']
  by_cases h₁ : 1 ≤ u+(m:ℝ)/d
  · refine ⟨m,?_⟩
    unfold line
    linarith only [h,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h₁)]
  by_cases h₂ : u+((m:ℝ)+1)/d ≤ 0
  · obtain ⟨j,hj⟩ := positive_line hd u
    exact ⟨j,by linarith only [he,mul_nonpos_of_nonpos_of_nonneg h₂ hpos,mul_pos hn hj]⟩
  refine ⟨m+1,?_⟩
  unfold line
  push_cast
  rcases le_total C (N*(d/(d+1))^(m+1)) with h₃|h₃
  · linarith only [he,mul_le_mul_of_nonneg_left h₃ (le_of_not_ge h₂)]
  have hh : N*(d/(d+1))^m+(u+m/d-1)*(N*(d/(d+1))^(m+1)) =
      N*((u+((m:ℝ)+1)/d)*(d/(d+1))^(m+1)) := by
    rw [pow_succ]
    field_simp
    ring
  linarith only [hh,h,mul_le_mul_of_nonpos_left h₃ (show u+m/d-1 ≤ 0 by linarith)]

#print axioms precise_gap
#print axioms precise_round
#print axioms near_integer
end BitEntropy
