import Mathlib

/-!
Rank window for complementary colourings.  This file checks the weighted comparison
and summation once the rank and sensitivity hypotheses in the note are supplied.
No graph enumeration and no import of the old project files.
-/
namespace RankWindow

/-- K is split into active and unused components of the contracted matroid.
Z and U denote respectively the unused partition sum and its neither-spanning part.
D is the active deletion difference, P the active contraction sum, R the active
neither-spanning correction. -/
theorem inactive (x Z U D P R : ℝ) (h : D = x^2 * P + R) :
    x^2 * (Z * P) + U * R = U * D + (Z - U) * x^2 * P := by
  rw [h]
  ring

/-- Uniform colourings, conditioned on a common bit.  The two odd means are
opposite on the two faces.  The last two hypotheses are the face Harris bounds. -/
theorem pivotal (a b l m c d : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (ha : l ≤ a) (hb : m ≤ b) (hc : a*b ≤ c) (hd : (-a)*(-b) ≤ d) :
    l*m ≤ (c+d)/2 := by
  have h := mul_le_mul ha hb hm (hl.trans ha)
  rw [neg_mul_neg] at hd
  linarith

lemma mul_scale (x : ℝ) (k : ℕ) :
    x^(k+3) * x^(k+1) = x^(2*k+4) := by
  rw [← pow_add, show k+3+(k+1) = 2*k+4 by omega]

/-- Local weighted score for P at rank r and excess window k. The sign
s is the product of two differences. A negative cell has two rank deficits. -/
theorem plain_cell {x B s : ℝ} {r k d : ℕ} (hx : 1 ≤ x)
    (hs : s = 1 ∨ s = 0 ∨ s = -1)
    (hlo : s = 1 → r ≤ d) (hhi : s = -1 → d ≤ r+k)
    (hB : 1+x^k ≤ 2*B) :
    x^r * (1-B*(1-s)) ≤ x^d * s := by
  have hx0 : 0 ≤ x := by linarith
  have hK : 1 ≤ x^k := one_le_pow₀ hx
  have hp := pow_nonneg hx0 r
  rcases hs with h|h|h
  · have t := pow_le_pow_right₀ hx (hlo h)
    simpa [h] using t
  · rw [h]; nlinarith only [mul_nonneg hp (show 0 ≤ B-1 by linarith)]
  · have t := pow_le_pow_right₀ hx (hhi h)
    have v : x^r * x^k = x^(r+k) := by
      rw [← pow_add]
    rw [h]
    linarith only [t, v, mul_le_mul_of_nonneg_left hB hp]


/-- On the 00 face with both colours spanning after contraction, all four
contracted test bits equal one. Expanding D_a + J leaves two diagonal terms. -/
theorem both_full (a b c d : ℝ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    0 ≤ (a-b)*(c-d) + ((1-a)*(1-d)+(1-b)*(1-c)) := by
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]

/-- All possible 00 scores. The hypotheses are the bit bound on D_a,
nonnegativity of J, alignment when s=1, and the diagonal identity at full rank. -/
theorem zero_face {x s z a J : ℝ} {r d : ℕ} (hx : 1 ≤ x)
    (he : z = x*s + (x-1)*a + x*J) (ha : -1 ≤ a) (hj : 0 ≤ J)
    (hp : s = 1 → 0 ≤ a) (hd : d ≤ 2*r) (hf : d = 2*r → 0 ≤ a+J) :
    (s = 1 → x ≤ z) ∧ (s = 0 → 1-x ≤ z) ∧
    (s = -1 → -(x^2) ≤ z) ∧ (z < 0 → s = 0 → d < 2*r) := by
  have hJ := mul_nonneg (show 0 ≤ x by linarith) hj
  have hA := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [he,h]
    linarith only [hJ, mul_nonneg (sub_nonneg.mpr hx) (hp h)]
  · intro h
    rw [he,h]
    linarith only [hJ,hA]
  · intro h
    rw [he,h]
    linarith only [hJ,hA,sq_nonneg (x-1)]
  · intro h h0
    apply lt_of_le_of_ne hd
    intro h1
    rw [he,h0] at h
    linarith only [h,hj,mul_nonneg (sub_nonneg.mpr hx) (hf h1)]

/-- s is the contracted sign, z is the full per-cell deletion score AFTER
dividing by x^d in contraction ranks. No assumption on the absolute number of edges. -/
theorem deletion_cell {x B s z : ℝ} {k d : ℕ} (hx : 1 ≤ x)
    (hs : s = 1 ∨ s = 0 ∨ s = -1)
    (hlo : s = 1 → k+2 ≤ d) (hhi : s = -1 → d ≤ 2*k+2) (ht : z < 0 → s = 0 → d ≤ 2*k+3)
    (hp : s = 1 → x ≤ z) (hz : s = 0 → 1-x ≤ z) (hn : s = -1 → -(x^2) ≤ z)
    (hB : 1+x^(k+1) ≤ 2*B) (hC : 1+(x-1)*x^k ≤ B) :
    x^(k+3) * (1-B*(1-s)) ≤ x^d * z := by
  have hx0 : 0 ≤ x := by linarith
  have hpow := pow_nonneg hx0 d
  have hbase := pow_nonneg hx0 (k+3)
  rcases hs with h|h|h
  · rw [h]
    simp only [sub_self, mul_zero, sub_zero, mul_one]
    rw [show k+3 = k+2+1 by omega, pow_succ]
    exact mul_le_mul (pow_le_pow_right₀ hx (hlo h)) (hp h) hx0 hpow
  · rw [h]
    by_cases hneg : z < 0
    · have h1 := mul_le_mul_of_nonneg_left (hz h) hpow
      have h2 := mul_le_mul_of_nonpos_right (pow_le_pow_right₀ hx (ht hneg h))
        (show 1-x ≤ 0 by linarith)
      have hc := mul_le_mul_of_nonneg_left hC hbase
      have hw : x^(k+3) * x^k = x^(2*k+3) := by
        rw [← pow_add, show k+3+k = 2*k+3 by omega]
      linarith only [h1,h2,hc,congrArg (fun v : ℝ => v*(x-1)) hw]
    · have hb1 : 1 ≤ B := by
        linarith only [hC, mul_nonneg (sub_nonneg.mpr hx) (pow_nonneg hx0 k)]
      linarith only [mul_nonneg hpow (le_of_not_gt hneg), mul_nonneg hbase (sub_nonneg.mpr hb1)]
  · rw [h]
    have h1 := mul_le_mul_of_nonneg_left (hn h) hpow
    have h2 := mul_le_mul_of_nonpos_right (pow_le_pow_right₀ hx (hhi h))
      (show -(x^2) ≤ 0 by exact neg_nonpos.mpr (sq_nonneg x))
    have ht2 : x^(2*k+2) * x^2 = x^(2*k+4) := by rw [← pow_add]
    linarith only [h1,h2,ht2,mul_scale x k,mul_le_mul_of_nonneg_left hB hbase]


/-- Transfer an average signed gap to a weighted score, retaining all cells. -/
theorem transfer {ι : Type*} (V : Finset ι) (s W : ι → ℝ) (B L τ : ℝ)
    (hb : 0 ≤ B) (hl : 0 ≤ L) (hτ : B * (1-τ) ≤ 1)
    (hgap : (V.card:ℝ)*τ ≤ ∑ v ∈ V, s v)
    (hscore : ∀ v ∈ V, L*(1-B*(1-s v)) ≤ W v) :
    0 ≤ ∑ v ∈ V, W v := by
  apply le_trans _ (Finset.sum_le_sum hscore)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply mul_nonneg hl
  have h0 : 0 ≤ (V.card:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hgap hb, mul_le_mul_of_nonneg_left hτ h0]

/-- The two costs of the deletion estimate are at most x^(k+1). -/
theorem costs {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    1+x^(k+1) ≤ 2*x^(k+1) ∧ 1+(x-1)*x^k ≤ x^(k+1) := by
  constructor
  · linarith only [one_le_pow₀ hx (n := k+1)]
  · rw [pow_succ]
    linarith only [one_le_pow₀ hx (n := k)]

/-- Convert the q threshold to the input required in transfer. -/
theorem threshold {t τ : ℝ} (ht : 0 < t) (hτ : 0 ≤ τ)
    (hc : (1-τ)/(1+τ) ≤ t) : ((1+t⁻¹)/2)*(1-τ) ≤ 1 := by
  have h := (div_le_iff₀ (by linarith : 0 < 1+τ)).mp hc
  field_simp
  linarith

#print axioms costs
#print axioms threshold
#print axioms inactive
#print axioms pivotal
#print axioms plain_cell
#print axioms both_full
#print axioms zero_face
#print axioms deletion_cell
#print axioms transfer
end RankWindow
