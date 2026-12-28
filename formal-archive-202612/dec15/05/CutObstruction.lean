import Mathlib

/-!
A scalar obstruction for a cone of pointwise deletion certificates.
The identification of the four cuts and the rank computations are in the note.
-/
namespace CutObstruction

def Window (u a b c : ℝ) : Prop :=
  0 ≤ u ∧ -u ≤ a ∧ a ≤ u ∧ -u ≤ b ∧ b ≤ u ∧ -u ≤ c ∧ c ≤ u ∧
  0 ≤ a+b ∧ 0 ≤ a+c ∧ 0 ≤ b+c

private lemma row {u v a b c d e f : ℝ}
    (A : Window u a b c) (B : Window v d e f) (ha : a ≤ 0) :
    0 ≤ u*v + a*d + b*e + c*f := by
  unfold Window at A B
  obtain ⟨hu,ha0,_,_,hb,_,hc,hab,hac,_⟩ := A
  obtain ⟨hv,_,hd,he0,_,hf0,_,_,_,hef⟩ := B
  have had := mul_le_mul_of_nonpos_left hd ha
  by_cases h : e ≤ 0
  · have hbe := mul_le_mul_of_nonpos_right hb h
    have hcf : (-a)*(-e) ≤ c*f := mul_le_mul (by linarith) (by linarith)
      (by linarith) (by linarith)
    nlinarith only [had, hbe, hcf, mul_nonneg (show 0 ≤ u+a by linarith) (show 0 ≤ v+e by linarith)]
  by_cases k : f ≤ 0
  · have hcf := mul_le_mul_of_nonpos_right hc k
    have hbe : (-a)*(-f) ≤ b*e := mul_le_mul (by linarith) (by linarith)
      (by linarith) (by linarith)
    nlinarith only [had, hbe, hcf, mul_nonneg (show 0 ≤ u+a by linarith) (show 0 ≤ v+f by linarith)]
  have hbe := mul_nonneg (show 0 ≤ b by linarith) (le_of_not_ge h)
  have hcf := mul_nonneg (show 0 ≤ c by linarith) (le_of_not_ge k)
  nlinarith only [had, hbe, hcf, mul_nonneg (show 0 ≤ u+a by linarith) hv]

private lemma nonneg_or {u v a b c d e f : ℝ}
    (A : Window u a b c) (B : Window v d e f) :
    0 ≤ u*v + a*d + b*e + c*f ∨ (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) := by
  by_cases ha : a ≤ 0
  · exact .inl (row A B ha)
  by_cases hb : b ≤ 0
  · have A' : Window u b a c := by unfold Window at *; exact ⟨A.1, by grind⟩
    have B' : Window v e d f := by unfold Window at *; exact ⟨B.1, by grind⟩
    left
    linarith only [row A' B' hb]
  by_cases hc : c ≤ 0
  · have A' : Window u c a b := by unfold Window at *; exact ⟨A.1, by grind⟩
    have B' : Window v f d e := by unfold Window at *; exact ⟨B.1, by grind⟩
    left
    linarith only [row A' B' hc]
  exact .inr ⟨le_of_not_ge ha, le_of_not_ge hb, le_of_not_ge hc⟩

theorem four_scores {u v a b c d e f : ℝ}
    (A : Window u a b c) (B : Window v d e f) :
    0 ≤ u*v + a*d + b*e + c*f := by
  rcases nonneg_or A B with h | ⟨ha,hb,hc⟩
  · exact h
  rcases nonneg_or B A with h | ⟨hd,he,hf⟩
  · simpa only [mul_comm v, mul_comm d, mul_comm e, mul_comm f] using h
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg A.1 B.1)
    (mul_nonneg ha hd)) (mul_nonneg hb he)) (mul_nonneg hc hf)

theorem no_pointwise_bound {ι : Type*} (J : Finset ι)
    (x r : ℝ) (hr : r < x)
    (w u a b c v d e f : ι → ℝ)
    (hn : ∀ i ∈ J, 0 ≤ w i)
    (hA : ∀ i ∈ J, Window (u i) (a i) (b i) (c i))
    (hB : ∀ i ∈ J, Window (v i) (d i) (e i) (f i))
    (h0 : ∑ i ∈ J, w i * (u i * v i) ≤ x)
    (h1 : ∑ i ∈ J, w i * (a i * d i) ≤ -x)
    (h2 : ∑ i ∈ J, w i * (b i * e i) ≤ -x)
    (h3 : ∑ i ∈ J, w i * (c i * f i) ≤ r) : False := by
  have h := Finset.sum_nonneg (s := J) (fun i hi =>
    mul_nonneg (hn i hi) (four_scores (hA i hi) (hB i hi)))
  simp only [mul_add, Finset.sum_add_distrib] at h
  linarith only [h,h0,h1,h2,h3,hr]

#print axioms four_scores
#print axioms no_pointwise_bound

end CutObstruction
