import Mathlib.Tactic

/- Local lemmas for the simultaneous entropy obstruction.
   U is a finite space of ordered pairs of rows. invFiber compensates
   the frequency of a label read through a uniformly chosen pair. -/
namespace Erdos564OppositePair
open Finset

variable {U A B : Type*} [DecidableEq B]

noncomputable def invFiber (Ω : Finset U) (f : U → B) (b : B) : ℝ :=
  ((Ω.filter fun w => f w = b).card : ℝ)⁻¹

/-- The sum of inverse multiplicities charges each attained output once. -/
theorem one_read (Ω : Finset U) (f : U → B) (S : Finset B) :
    ∑ w ∈ Ω with f w ∈ S, invFiber Ω f (f w) ≤ (S.card : ℝ) := by
  let D := Ω.filter fun w => f w ∈ S
  have hm : ∀ w ∈ D, f w ∈ S := fun _ hw => (mem_filter.mp hw).2
  change ∑ w ∈ D, invFiber Ω f (f w) ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _b ∈ S, (1 : ℝ) := by
      refine sum_le_sum ?_
      intro b hb
      have he : D.filter (fun w => f w = b) = Ω.filter (fun w => f w = b) := by
        ext w
        simp only [D, mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hb⟩, h.2⟩⟩
      rw [he]
      have hc : ∑ w ∈ Ω with f w = b, invFiber Ω f (f w) =
          ∑ _w ∈ Ω with f _w = b, invFiber Ω f b := by
        apply sum_congr rfl
        intro w hw
        rw [(mem_filter.mp hw).2]
      rw [hc, sum_const, nsmul_eq_mul]
      unfold invFiber
      set x : ℝ := ((Ω.filter fun w => f w = b).card : ℝ)
      by_cases hx : x = 0
      · simp [hx]
      · rw [mul_inv_cancel₀ hx]
    _ = _ := by simp

/-- The independent second read g fixes at most |S| allowed inputs.
    After the first read's inverse-probability charge the cost is |S|².
    Uniform measures on Ω cancel the numerator in 1 / Pr[f = b]. -/
theorem two_reads (Ω : Finset U) (D : Finset A) (S : Finset B)
    (f : A → U → B) (g : A → B) (hg : Function.Injective g) :
    (∑ a ∈ D with g a ∈ S, ∑ w ∈ Ω with f a w ∈ S,
      invFiber Ω (f a) (f a w)) ≤ (S.card : ℝ)^2 := by
  let T := D.filter fun a => g a ∈ S
  have hs : T.image g ⊆ S := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp ha).2
  have hcard := card_le_card hs
  rw [card_image_of_injective _ hg] at hcard
  calc
    _ ≤ ∑ _a ∈ T, (S.card : ℝ) := sum_le_sum fun a _ => one_read Ω (f a) S
    _ = (T.card : ℝ) * (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Passing from a random full partition to a deterministic partition. -/
theorem partition_witness (P : Finset U) (w : U → ℝ) (T : ℝ)
    (h : (P.card : ℝ) * T < ∑ p ∈ P, w p) : ∃ p ∈ P, T < w p := by
  by_contra! hn
  have he := sum_le_card_nsmul P w T hn
  rw [nsmul_eq_mul] at he
  exact (not_lt.mpr he) h

/-- A block's average charge loses at most k² times its failure probability. -/
theorem block_budget {k D h bad n : ℝ} (hk : 0 < k) (hD : 0 < D)
    (hw : 10000*D*k ≤ h) (hb : bad*k ≤ 448*D) (hn : k ≤ 6*n) :
    100*D*k^2 < n*(h - bad*k^2) := by
  have hlow : 9552*D*k ≤ h - bad*k^2 := by
    nlinarith only [hw, mul_le_mul_of_nonneg_right hb hk.le]
  have hp : 0 < D*k^2 := by positivity
  have hn' : 0 ≤ n := by linarith
  linarith only [hp, mul_le_mul_of_nonneg_left hlow hn',
    mul_le_mul_of_nonneg_right hn (show 0 ≤ D*k by positivity)]

noncomputable def expo (a j : ℝ) := j*a + j*(j-1)*(j-2)/6

theorem chord {a x r : ℝ} (hx : 3 ≤ x) (hr : x ≤ r) :
    (r-3) * expo a x ≤ (r-x) * expo a 3 + (x-3) * expo a r := by
  have he : 0 ≤ (r-x)*(x-3)*(r-3)*(r+x) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by linarith)
  unfold expo
  linarith only [he]

/-- Sampling fewer rows preserves a clipped amount of log-surprise.
    The logarithm base here is e. -/
theorem sampled_log {p m : ℝ} (hp : 0 < p) (hm : 0 < m) :
    min (-Real.log p) (Real.log m) - Real.log 10 ≤
      -Real.log (2*p + 8/m) := by
  have hsum : 0 < 2*p + 8/m := by positivity
  by_cases h : 1/m ≤ p
  · have hle : 2*p + 8/m ≤ 10*p := by
      rw [show (8:ℝ)/m = 8*(1/m) by ring]
      linarith
    have hc := Real.log_le_log hsum hle
    rw [Real.log_mul (by norm_num) hp.ne'] at hc
    linarith [min_le_left (-Real.log p) (Real.log m)]
  · have hle : 2*p + 8/m ≤ 10/m := by
      have hlt := lt_of_not_ge h
      rw [show (8:ℝ)/m = 8*(1/m) by ring, show (10:ℝ)/m = 10*(1/m) by ring]
      linarith
    have hc := Real.log_le_log hsum hle
    rw [Real.log_div (by norm_num) hm.ne'] at hc
    linarith [min_le_right (-Real.log p) (Real.log m)]

/-- Inner endpoint for the sparse intersection regime. -/
theorem sparse_endpoint {D k ℓ b : ℝ} (hD : 10 ≤ D) (hk : 100*D ≤ k)
    (hl : k^2/6 - D*k ≤ ℓ) (hb : b ≤ 2*k) :
    (k-16*D)*(b-ℓ) + (k-16*D)^3/6 ≤ -2*D*k^2 := by
  have hp : 0 < D := by linarith
  have hkp : 0 < k := by linarith
  have ha : 5*(k-16*D) ≥ 4*k := by linarith
  have ht : b-ℓ+(k-16*D)^2/6 ≤ -3*D*k := by
    nlinarith only [hl,hb, mul_le_mul_of_nonneg_left hk hp.le,
      mul_le_mul_of_nonneg_right hD hkp.le]
  have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ k-16*D by linarith)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ D*k by positivity)
  linarith only [h1, h2, show 0 < D*k^2 by positivity]

theorem anchor_coin : (3/5 : ℝ)^3 < (1/2 : ℝ)^2 := by norm_num

theorem anchor_slack {k u : ℝ} (hk : 100 ≤ k) (hu : 99*k ≤ 100*u) :
    (1 + 6*k)*(k^2/6) + k^3/5 ≤ (2/3)*(4*k)*(u*(u-1)/2) := by
  have he : 0 ≤ (100*u-99*k)*(100*u+99*k-100)*k :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hx := mul_le_mul_of_nonneg_right hk (sq_nonneg k)
  linarith only [he,hx,sq_nonneg k]

#print axioms one_read
#print axioms two_reads
#print axioms partition_witness
#print axioms block_budget
#print axioms chord
#print axioms sampled_log
#print axioms sparse_endpoint
#print axioms anchor_coin
#print axioms anchor_slack
end Erdos564OppositePair
