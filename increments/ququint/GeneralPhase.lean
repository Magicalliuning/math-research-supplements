import PeakSector

/-!
# Global and multi-line coherence bounds without window restrictions
Liuning Peng (@Magicalliuning), with Antigravity.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintAlignment QuquintPeak
namespace QuquintGeneral
noncomputable section

def diag (ψ : F2 → ℂ) : ℝ :=
  ∑ u ∈ S, ∑ w ∈ S, ∑ x : F2, ‖term ψ u w x‖ ^ 2

def cross (ψ : F2 → ℂ) : ℝ :=
  ∑ u ∈ S, ∑ w ∈ S, ∑ x : F2, ∑ y ∈ (univ : Finset F2).erase x,
    (term ψ u w x * star (term ψ u w y)).re

def rowConcAt (α : ℝ) (ψ : F2 → ℂ) (u : F2) : Prop :=
  α * ∑ w ∈ S, ∑ x : F2, ‖term ψ u w x‖ ^ 2 ≤ rowE ψ u

def phaseLineAt (α : ℝ) (ψ : F2 → ℂ) (u : F2) : Prop :=
  ∀ w ∈ S, ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ x : F2,
    Real.sqrt α * ‖term ψ u w x‖ ≤ (γ * term ψ u w x).re

lemma term_norm_sq (ψ : F2 → ℂ) (u w x : F2) :
    ‖term ψ u w x‖ ^ 2 =
      (‖ψ (x + w + u)‖ ^ 2 * ‖ψ (x + w)‖ ^ 2) * (‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) := by
  unfold term
  simp only [norm_mul, norm_star, mul_pow]

lemma row_diag_sum (ψ : F2 → ℂ) (u : F2) :
    (∑ w ∈ S, ∑ x : F2, ‖term ψ u w x‖ ^ 2) =
      C ψ u ^ 2 - ∑ x : F2, (‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 := by
  let q := fun x : F2 => ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
  have hsum : (∑ x : F2, q x) = C ψ u := rfl
  have allw : (∑ w : F2, ∑ x : F2, q (x + w) * q x) = C ψ u ^ 2 := by
    rw [sum_comm, ← hsum, pow_two, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ q fun _ => rfl
  have hterm (w x : F2) : ‖term ψ u w x‖ ^ 2 = q (x + w) * q x := by
    exact term_norm_sq ψ u w x
  simp_rw [hterm]
  rw [S, sum_erase_eq_sub (mem_univ (0 : F2)), allw]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [add_zero, sq]

lemma diag_eq (ψ : F2 → ℂ) :
    diag ψ = (∑ u ∈ S, C ψ u ^ 2) - C ψ 0 ^ 2 + ∑ x : F2, ‖ψ x‖ ^ 8 := by
  unfold diag
  simp_rw [row_diag_sum]
  rw [sum_sub_distrib]
  have hsub : (∑ u ∈ S, ∑ x : F2, (‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2) =
      C ψ 0 ^ 2 - ∑ x : F2, ‖ψ x‖ ^ 8 := by
    have hall : (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 4 * ‖ψ x‖ ^ 4) = C ψ 0 ^ 2 := by
      rw [sum_comm]
      have h0 : C ψ 0 = ∑ x : F2, ‖ψ x‖ ^ 4 := by
        unfold C
        refine sum_congr rfl fun x _ => ?_
        rw [add_zero]
        ring
      rw [h0, pow_two, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => ‖ψ y‖ ^ 4) fun _ => rfl
    have heq (u x : F2) : (‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 = ‖ψ (x + u)‖ ^ 4 * ‖ψ x‖ ^ 4 := by
      ring
    simp_rw [heq]
    rw [S, sum_erase_eq_sub (mem_univ (0 : F2)), hall]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [add_zero]
    ring
  rw [hsub]
  ring

lemma diag_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (1 - C ψ 0) ^ 2 / 24 - 24 / 25 * C ψ 0 ^ 2 + V ψ / 2 ≤ diag ψ := by
  have mass : (∑ u ∈ S, C ψ u) = 1 - C ψ 0 :=
    (OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1.proof_H1 ψ hn).1
  let a := (1 - C ψ 0) / 24
  have hv : V ψ = 2 * ((∑ u ∈ S, C ψ u ^ 2) - (1 - C ψ 0) ^ 2 / 24) := by
    have hex (u : F2) : (C ψ u - a) ^ 2 = C ψ u ^ 2 - 2 * a * C ψ u + a ^ 2 := by ring
    change 2 * (∑ u ∈ S, (C ψ u - a) ^ 2) = _
    simp_rw [hex]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mass, sum_const, sizeS, nsmul_eq_mul]
    unfold a
    push_cast
    ring
  have hcs : C ψ 0 ^ 2 ≤ 25 * ∑ x : F2, ‖ψ x‖ ^ 8 := by
    have h0 : C ψ 0 = ∑ x : F2, ‖ψ x‖ ^ 4 := by
      unfold C
      refine sum_congr rfl fun x _ => ?_
      rw [add_zero]
      ring
    rw [h0]
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset F2)) (f := fun x => ‖ψ x‖ ^ 4)
    rw [card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card]] at h
    push_cast at h
    have heq (x : F2) : (‖ψ x‖ ^ 4) ^ 2 = ‖ψ x‖ ^ 8 := by ring
    simpa only [heq] using h
  rw [diag_eq]
  linarith only [hv, hcs]

lemma norm_sq_sum_split (q : F2 → ℂ) :
    ‖∑ x : F2, q x‖ ^ 2 =
      (∑ x : F2, ‖q x‖ ^ 2) +
        ∑ x : F2, ∑ y ∈ (univ : Finset F2).erase x, (q x * star (q y)).re := by
  have hmul : ((‖∑ x : F2, q x‖ ^ 2 : ℝ) : ℂ) =
      (∑ x : F2, q x) * star (∑ y : F2, q y) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hre : ‖∑ x : F2, q x‖ ^ 2 = ((∑ x : F2, q x) * star (∑ y : F2, q y)).re := by
    have := congrArg Complex.re hmul
    simpa only [Complex.ofReal_re] using this
  rw [hre, star_sum, sum_mul]
  simp_rw [mul_sum]
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum]
  have hsplit (x : F2) :
      (∑ y : F2, (q x * star (q y)).re) =
        ‖q x‖ ^ 2 + ∑ y ∈ (univ : Finset F2).erase x, (q x * star (q y)).re := by
    rw [← add_sum_erase _ _ (mem_univ x)]
    congr 1
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hsplit]
  rw [sum_add_distrib]

lemma off_eq_diag_add_cross (ψ : F2 → ℂ) :
    off ψ = diag ψ + cross ψ := by
  unfold off diag cross
  change (∑ u ∈ S, ∑ w ∈ S, ‖∑ x : F2, term ψ u w x‖ ^ 2) = _
  simp_rw [norm_sq_sum_split]
  simp_rw [sum_add_distrib]

/-- Global incoherent-energy threshold `α = 2/39` (`≈ 0.05128`) without any window hypothesis.
Compare with the interior `P = 49/625` Fourier dual of `Tr(z³)`, where `off / diag ≈ 0.04868`. -/
theorem global_energy (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : (2 / 39 : ℝ) * diag ψ ≤ off ψ) :
    49 / 625 + 1 / 50000 ≤ purity ψ := by
  have hd := diag_lower ψ hn
  have hv : 0 ≤ V ψ := by unfold V; positivity
  have hf := QuquintAlignment.formula ψ hn
  linarith only [h, hd, hv, hf, sq_nonneg (C ψ 0 - 250 / 3031)]

/-- Equivalent cross-correlation form directly linked to the `AngleEnergy` / `OriginTriple` cosine sum. -/
theorem global_cross (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : -(37 / 39 : ℝ) * diag ψ ≤ cross ψ) :
    49 / 625 + 1 / 50000 ≤ purity ψ := by
  apply global_energy ψ hn
  rw [off_eq_diag_add_cross]
  linarith only [h]

/-- Pointwise sector corollary on all `24 × 24` pairs with half-angle `arccos(√(2/39)) ≈ 76.93°`. -/
theorem global_phase (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : ∀ u ∈ S, ∀ w ∈ S, ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ x : F2,
      Real.sqrt (2 / 39) * ‖term ψ u w x‖ ≤ (γ * term ψ u w x).re) :
    49 / 625 + 1 / 50000 ≤ purity ψ := by
  apply global_energy ψ hn
  unfold diag off
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨γ, hγ, hp⟩ := h u hu w hw
  let q := term ψ u w
  have leg : Real.sqrt (2 / 39) * (∑ x, ‖q x‖) ≤ ‖∑ x, q x‖ := by
    have h1 : Real.sqrt (2 / 39) * (∑ x, ‖q x‖) ≤ (γ * ∑ x, q x).re := by
      rw [mul_sum, mul_sum, Complex.re_sum]
      exact sum_le_sum fun x _ => hp x
    apply h1.trans
    simpa only [norm_mul, hγ, one_mul] using Complex.re_le_norm (γ * ∑ x, q x)
  have hs : (∑ x, ‖q x‖ ^ 2) ≤ (∑ x, ‖q x‖) ^ 2 := by
    rw [pow_two (∑ x, ‖q x‖), mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun y => ‖q y‖) (fun y _ => norm_nonneg _) hx) (norm_nonneg _)
  have g := pow_le_pow_left₀ (by positivity) leg 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at g
  exact le_trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2 / 39)) g

lemma row_from_phaseAt {α : ℝ} (hα : 0 ≤ α) {ψ : F2 → ℂ} {u : F2}
    (h : phaseLineAt α ψ u) : rowConcAt α ψ u := by
  unfold rowConcAt rowE
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨γ, hγ, hp⟩ := h w hw
  let q := term ψ u w
  have leg : Real.sqrt α * (∑ x, ‖q x‖) ≤ ‖∑ x, q x‖ := by
    have h1 : Real.sqrt α * (∑ x, ‖q x‖) ≤ (γ * ∑ x, q x).re := by
      rw [mul_sum, mul_sum, Complex.re_sum]
      exact sum_le_sum fun x _ => hp x
    apply h1.trans
    simpa only [norm_mul, hγ, one_mul] using Complex.re_le_norm (γ * ∑ x, q x)
  have hs : (∑ x, ‖q x‖ ^ 2) ≤ (∑ x, ‖q x‖) ^ 2 := by
    rw [pow_two (∑ x, ‖q x‖), mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun y => ‖q y‖) (fun y _ => norm_nonneg _) hx) (norm_nonneg _)
  have g := pow_le_pow_left₀ (by positivity) leg 2
  rw [mul_pow, Real.sq_sqrt hα] at g
  exact le_trans (mul_le_mul_of_nonneg_left hs hα) g

lemma momentAt {α : ℝ} (hα : 0 ≤ α) (ψ : F2 → ℂ) (u : F2)
    (h : rowConcAt α ψ u) (a : ℝ) (ha : maxOn (probs ψ) u a) :
    α * (C ψ u ^ 2 - a * C ψ u) ≤ rowE ψ u := by
  let q := fun x : F2 => ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
  have hsum : (∑ x : F2, q x) = C ψ u := rfl
  have bound (x : F2) : q x ≤ a := (mul_comm _ _).trans_le (ha.2 x)
  have t : (∑ x : F2, q x ^ 2) ≤ a * C ψ u := by
    rw [← hsum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (bound x) (by unfold q; positivity)
  have rd := row_diag_sum ψ u
  unfold rowConcAt at h
  rw [rd] at h
  linarith only [h, mul_le_mul_of_nonneg_left t hα]

lemma diffuse_sharp (p : F2 → ℝ) (hn : ∑ i, p i = 1)
    (x y z t : F2) (a : x ≠ y) (b : x ≠ z) (d : x ≠ t)
    (e : y ≠ z) (g : y ≠ t) (h : z ≠ t) :
    p x * p y + p z * p t ≤ 63 / 110 * c p - 3 / 275 := by
  let A : Finset F2 := {x, y, z, t}
  have eq (i : F2) :
      63 / 110 * (p i) ^ 2 - (6 / 275) * p i + 2 / 9625 +
        (if i ∈ A then (1 / 700 : ℝ) - (1 / 2) * (p i) ^ 2 else 0) ≥ 0 := by
    by_cases hi : i ∈ A
    · simp only [hi, if_true]
      linarith only [sq_nonneg (p i - 3 / 20)]
    · simp only [hi, if_false]
      linarith only [sq_nonneg (p i - 2 / 105)]
  have u := sum_nonneg (s := univ) (fun i _ => eq i)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hn,
    sum_const, card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card], nsmul_eq_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter] at u
  unfold A at u
  rw [sum_insert (by simp only [mem_insert, mem_singleton]; tauto),
    sum_insert (by simp only [mem_insert, mem_singleton]; tauto), sum_pair h] at u
  push_cast at u
  unfold c
  linarith only [u, sq_nonneg (p x - p y), sq_nonneg (p z - p t)]

theorem jointPeak_sharp (p : F2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    {u : F2} (hu : u ≠ 0) {a b : ℝ} (ha : maxOn p u a) (hb : maxOn p (u + u) b) :
    a + b ≤ 63 / 110 * c p - 3 / 275 ∨ a + b ≤ c p / 2 + (col p u + col p (u + u)) - 1 / 12 := by
  obtain ⟨x, rfl⟩ := ha.1
  obtain ⟨y, rfl⟩ := hb.1
  have aux : u + u ≠ 0 ∧ u ≠ u + u ∧ u ≠ -(u + u) ∧ -u ≠ u + u ∧ -u ≠ -(u + u) := by
    have m : ∀ z : F2, z ≠ 0 → z + z ≠ 0 ∧ z ≠ z + z ∧ z ≠ -(z + z) ∧
      -z ≠ z + z ∧ -z ≠ -(z + z) := by decide
    exact m u hu
  obtain ⟨h2, he, hf, hg, hh⟩ := aux
  have hd : u ∈ shifts u ∧ -u ∈ shifts u ∧ u + u ∈ shifts u ∧ -(u + u) ∈ shifts u := by
    rw [shifts, toFour hu]
    simp
  obtain ⟨u1, u2, u3, u4⟩ := hd
  by_cases e : x = y
  · subst y; exact Or.inr (compete p hp hn hu u1 u3 hu h2 he x)
  by_cases f : x = y + (u + u)
  · right
    have z := compete p hp hn hu u1 u4 hu (neg_ne_zero.mpr h2) hf x
    rw [show x + -(u + u) = y by rw [f]; abel] at z
    rw [← f, mul_comm (p y)]
    exact z
  by_cases g : x + u = y
  · right
    have z := compete p hp hn hu u2 u3 (neg_ne_zero.mpr hu) h2 hg y
    rw [show y + -u = x by rw [← g]; abel] at z
    rw [g, mul_comm (p x)]
    exact z
  by_cases j : x + u = y + (u + u)
  · right
    have z := compete p hp hn hu u2 u4 (neg_ne_zero.mpr hu) (neg_ne_zero.mpr h2) hh (x + u)
    rw [show x + u + -u = x by abel, show x + u + -(u + u) = y by rw [j]; abel] at z
    rw [← j, mul_comm (p x), mul_comm (p y)]
    exact z
  exact Or.inl (diffuse_sharp p hn _ _ _ _ (by simpa using hu) e f g j (by simpa using h2))

private lemma scalar_gen {α m c0 : ℝ} {ε : ℝ → ℝ} (hα : 0 ≤ α)
    (hcomp : ∀ s t cv H : ℝ, (H = m * cv - c0 ∨ H = cv / 2 + s - 1 / 12) →
      ε cv ≤ 2 * (s - (1 - cv) / 12) ^ 2 + 2 * t ^ 2 + α * (s ^ 2 + t ^ 2 - (s + t) * H))
    (x y cv a b Vline Eline : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (peak : a + b ≤ m * cv - c0 ∨ a + b ≤ cv / 2 + (x + y) - 1 / 12)
    (hv : 4 * ((x - (1 - cv) / 24) ^ 2 + (y - (1 - cv) / 24) ^ 2) ≤ Vline)
    (he : 2 * (α * (x ^ 2 - a * x) + α * (y ^ 2 - b * y)) ≤ Eline) :
    ε cv ≤ Vline + Eline := by
  obtain ⟨H, h1, h2⟩ : ∃ H, (H = m * cv - c0 ∨ H = cv / 2 + (x + y) - 1 / 12) ∧ a + b ≤ H := by
    rcases peak with k | k
    · exact ⟨_, Or.inl rfl, k⟩
    · exact ⟨_, Or.inr rfl, k⟩
  rcases le_total x y with h | h
  · linarith only [hcomp (x + y) (y - x) cv H h1, he, hv,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hy) hα,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha) hα]
  · linarith only [hcomp (x + y) (x - y) cv H h1, he, hv,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hx) hα,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hb) hα]

/-- One-line row-summed coherence bound at `α = 4/5` (sharpened from `9/10` in `PeakEnergy`). -/
theorem one_line_4_5 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (u : F2) (hu : u ≠ 0) (h₁ : rowConcAt (4 / 5) ψ u) (h₂ : rowConcAt (4 / 5) ψ (u + u)) :
    49 / 625 + 1 / 50000 ≤ purity ψ := by
  have hp (x : F2) : 0 ≤ probs ψ x := sq_nonneg _
  have cn : c (probs ψ) = C ψ 0 := by simp [c, C, probs, sq]
  obtain ⟨a, ha⟩ := attained (probs ψ) u
  obtain ⟨b, hb⟩ := attained (probs ψ) (u + u)
  have pk := jointPeak_sharp _ hp hn hu ha hb
  rw [cn] at pk
  have posa : 0 ≤ a := by obtain ⟨x, rfl⟩ := ha.1; exact mul_nonneg (hp _) (hp _)
  have posb : 0 ≤ b := by obtain ⟨x, rfl⟩ := hb.1; exact mul_nonneg (hp _) (hp _)
  have sub : L u ⊆ S := filter_subset _ _
  let F := fun v => (C ψ v - (1 - C ψ 0) / 24) ^ 2
  have vf : (∑ v ∈ L u, F v) ≤ ∑ v ∈ S, F v :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  rw [fourSum hu F (fun v => by unfold F; rw [even_C])] at vf
  have eg : (∑ v ∈ L u, rowE ψ v) ≤ off ψ :=
    sum_le_sum_of_subset_of_nonneg (f := rowE ψ) sub fun _ _ _ => by unfold rowE; positivity
  rw [fourSum hu _ (fun v => by simp [rowE, even_G])] at eg
  have vm : 4 * (F u + F (u + u)) ≤ V ψ := by
    change 4 * (F u + F (u + u)) ≤ 2 * ∑ v ∈ S, F v
    linarith only [vf]
  have em := (mul_le_mul_of_nonneg_left
    (add_le_add (momentAt (by norm_num) ψ u h₁ a ha)
      (momentAt (by norm_num) ψ (u + u) h₂ b hb)) (by norm_num : (0 : ℝ) ≤ 2)).trans eg
  have hc (v : F2) : 0 ≤ C ψ v := by unfold C; positivity
  have hcomp (s t cv H : ℝ) (caseH : H = 63 / 110 * cv - 3 / 275 ∨ H = cv / 2 + s - 1 / 12) :
      13 / 12 * (cv - 1 / 25) * (37 / 325 - cv) + 1 / 50000 ≤
        2 * (s - (1 - cv) / 12) ^ 2 + 2 * t ^ 2 + (4 / 5 : ℝ) * (s ^ 2 + t ^ 2 - (s + t) * H) := by
    rcases caseH with rfl | rfl
    · linarith only [sq_nonneg (s - (103 / 4620) * cv - (1339 / 23100)),
        sq_nonneg (t - (9 / 110) * cv + (3 / 1925)),
        sq_nonneg (cv - (1914967 / 20526580))]
    · linarith only [sq_nonneg (s - (1 / 5) * t - (1 / 60) * cv - (1 / 15)),
        sq_nonneg (t - (31 / 408) * cv + (1 / 408)),
        sq_nonneg (cv - (1211 / 13231))]
  have low := scalar_gen (by norm_num) hcomp (C ψ u) (C ψ (u + u)) (C ψ 0) a b (V ψ) (off ψ)
    (hc _) (hc _) posa posb pk vm em
  linarith only [low, QuquintAlignment.formula ψ hn]

theorem one_line_phase_4_5 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    {u : F2} (hu : u ≠ 0) (h₁ : phaseLineAt (4 / 5) ψ u) (h₂ : phaseLineAt (4 / 5) ψ (u + u)) :
    49 / 625 + 1 / 50000 ≤ purity ψ :=
  one_line_4_5 ψ hn u hu (row_from_phaseAt (by norm_num) h₁) (row_from_phaseAt (by norm_num) h₂)

/-- General `k`-line theorem for pairwise disjoint lines `L u` (`u ∈ U`) using `jointPeak_sharp`. -/
theorem multi_line_of_rowConc {α ε : ℝ} (hα : 0 ≤ α) (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (U : Finset F2) (hne : U.Nonempty) (hU0 : ∀ u ∈ U, u ≠ 0)
    (hdisj : (U : Set F2).PairwiseDisjoint L)
    (hconc : ∀ u ∈ U, rowConcAt α ψ u ∧ rowConcAt α ψ (u + u))
    (hcomp : ∀ s t cv H : ℝ, (H = 63 / 110 * cv - 3 / 275 ∨ H = cv / 2 + s - 1 / 12) →
      (13 / 12 * (cv - 1 / 25) * (37 / 325 - cv) + ε) / (U.card : ℝ) ≤
        2 * (s - (1 - cv) / 12) ^ 2 + 2 * t ^ 2 + α * (s ^ 2 + t ^ 2 - (s + t) * H)) :
    49 / 625 + ε ≤ purity ψ := by
  have hp (x : F2) : 0 ≤ probs ψ x := sq_nonneg _
  have cn : c (probs ψ) = C ψ 0 := by simp [c, C, probs, sq]
  let F := fun v => (C ψ v - (1 - C ψ 0) / 24) ^ 2
  have hc (v : F2) : 0 ≤ C ψ v := by unfold C; positivity
  have perLine (u : F2) (hu : u ∈ U) :
      (13 / 12 * (C ψ 0 - 1 / 25) * (37 / 325 - C ψ 0) + ε) / (U.card : ℝ) ≤
        2 * ∑ v ∈ L u, F v + ∑ v ∈ L u, rowE ψ v := by
    have hu0 := hU0 u hu
    obtain ⟨a, ha⟩ := attained (probs ψ) u
    obtain ⟨b, hb⟩ := attained (probs ψ) (u + u)
    have pk := jointPeak_sharp _ hp hn hu0 ha hb
    rw [cn] at pk
    have posa : 0 ≤ a := by obtain ⟨x, rfl⟩ := ha.1; exact mul_nonneg (hp _) (hp _)
    have posb : 0 ≤ b := by obtain ⟨x, rfl⟩ := hb.1; exact mul_nonneg (hp _) (hp _)
    have hv : 2 * ∑ v ∈ L u, F v = 4 * (F u + F (u + u)) := by
      rw [fourSum hu0 F (fun v => by unfold F; rw [even_C])]
      ring
    have he0 : ∑ v ∈ L u, rowE ψ v = 2 * (rowE ψ u + rowE ψ (u + u)) :=
      fourSum hu0 _ (fun v => by simp [rowE, even_G])
    have he : 2 * (α * (C ψ u ^ 2 - a * C ψ u) + α * (C ψ (u + u) ^ 2 - b * C ψ (u + u))) ≤
        ∑ v ∈ L u, rowE ψ v := by
      rw [he0]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (momentAt hα ψ u (hconc u hu).1 a ha)
          (momentAt hα ψ (u + u) (hconc u hu).2 b hb)) (by norm_num)
    exact scalar_gen hα hcomp (C ψ u) (C ψ (u + u)) (C ψ 0) a b
      (2 * ∑ v ∈ L u, F v) (∑ v ∈ L u, rowE ψ v) (hc _) (hc _) posa posb pk hv.symm.le he
  have hsum := sum_le_sum perLine
  have hcard : (U.card : ℝ) * ((13 / 12 * (C ψ 0 - 1 / 25) * (37 / 325 - C ψ 0) + ε) /
      (U.card : ℝ)) = 13 / 12 * (C ψ 0 - 1 / 25) * (37 / 325 - C ψ 0) + ε :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne')
  rw [sum_const, nsmul_eq_mul, hcard, sum_add_distrib, ← mul_sum, ← sum_biUnion hdisj,
    ← sum_biUnion hdisj] at hsum
  have hsub : U.biUnion L ⊆ S := by
    intro v hv
    obtain ⟨u, _, huv⟩ := mem_biUnion.mp hv
    exact filter_subset _ _ huv
  have hVle : 2 * ∑ v ∈ U.biUnion L, F v ≤ V ψ := by
    change 2 * ∑ v ∈ U.biUnion L, F v ≤ 2 * ∑ v ∈ S, F v
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (by norm_num)
  have hEle : ∑ v ∈ U.biUnion L, rowE ψ v ≤ off ψ :=
    sum_le_sum_of_subset_of_nonneg (f := rowE ψ) hsub fun _ _ _ => by unfold rowE; positivity
  linarith only [hsum, hVle, hEle, QuquintAlignment.formula ψ hn]

/-- Two distinct lines (8 shifts): `α = 3/10` suffices (sector half-angle `≈ 56.79°`). -/
theorem two_lines (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (U : Finset F2) (hcard : U.card = 2) (hU0 : ∀ u ∈ U, u ≠ 0)
    (hdisj : (U : Set F2).PairwiseDisjoint L)
    (hconc : ∀ u ∈ U, rowConcAt (3 / 10) ψ u ∧ rowConcAt (3 / 10) ψ (u + u)) :
    49 / 625 + 1 / 50000 ≤ purity ψ := by
  refine multi_line_of_rowConc (by norm_num) ψ hn U (card_pos.mp (by omega)) hU0 hdisj hconc ?_
  rw [hcard]
  push_cast
  intro s t cv H caseH
  rcases caseH with rfl | rfl
  · linarith only [sq_nonneg (s + (533 / 15180) * cv - (2723 / 37950)),
      sq_nonneg (t - (189 / 5060) * cv + (9 / 12650)),
      sq_nonneg (cv - (1383148 / 15292895))]
  · linarith only [sq_nonneg (s - (3 / 40) * t + (11 / 240) * cv - (37 / 480)),
      sq_nonneg (t - (109 / 3662) * cv + (3 / 7324)),
      sq_nonneg (cv - (5324 / 60349))]

/-- Three distinct lines (12 shifts): `α = 11/60` suffices (sector half-angle `≈ 64.65°`). -/
theorem three_lines (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (U : Finset F2) (hcard : U.card = 3) (hU0 : ∀ u ∈ U, u ≠ 0)
    (hdisj : (U : Set F2).PairwiseDisjoint L)
    (hconc : ∀ u ∈ U, rowConcAt (11 / 60) ψ u ∧ rowConcAt (11 / 60) ψ (u + u)) :
    49 / 625 + 1 / 100000 ≤ purity ψ := by
  refine multi_line_of_rowConc (by norm_num) ψ hn U (card_pos.mp (by omega)) hU0 hdisj hconc ?_
  rw [hcard]
  push_cast
  intro s t cv H caseH
  rcases caseH with rfl | rfl
  · linarith only [sq_nonneg (s + (137 / 2620) * cv - (497 / 6550)),
      sq_nonneg (t - (63 / 2620) * cv + (3 / 6550)),
      sq_nonneg (cv - (259222 / 2890655))]
  · linarith only [sq_nonneg (s - (11 / 240) * t + (29 / 480) * cv - (229 / 2880)),
      sq_nonneg (t - (2321 / 125518) * cv + (121 / 753108)),
      sq_nonneg (cv - (1448329 / 16581384))]

/-- Four distinct lines (16 shifts): `α = 2/15` suffices (sector half-angle `≈ 68.58°`). -/
theorem four_lines (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (U : Finset F2) (hcard : U.card = 4) (hU0 : ∀ u ∈ U, u ≠ 0)
    (hdisj : (U : Set F2).PairwiseDisjoint L)
    (hconc : ∀ u ∈ U, rowConcAt (2 / 15) ψ u ∧ rowConcAt (2 / 15) ψ (u + u)) :
    49 / 625 + 1 / 200000 ≤ purity ψ := by
  refine multi_line_of_rowConc (by norm_num) ψ hn U (card_pos.mp (by omega)) hU0 hdisj hconc ?_
  rw [hcard]
  push_cast
  intro s t cv H caseH
  rcases caseH with rfl | rfl
  · linarith only [sq_nonneg (s + (53 / 880) * cv - (1369 / 17600)),
      sq_nonneg (t - (63 / 3520) * cv + (3 / 8800)),
      sq_nonneg (cv - (2153182 / 24071305))]
  · linarith only [sq_nonneg (s - (1 / 30) * t + (1 / 15) * cv - (29 / 360)),
      sq_nonneg (t - (13 / 959) * cv + (1 / 11508)),
      sq_nonneg (cv - (16557 / 190187))]

/-- Five distinct lines (20 shifts): `α = 11/100` suffices (sector half-angle `≈ 70.63°`). -/
theorem five_lines (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (U : Finset F2) (hcard : U.card = 5) (hU0 : ∀ u ∈ U, u ≠ 0)
    (hdisj : (U : Set F2).PairwiseDisjoint L)
    (hconc : ∀ u ∈ U, rowConcAt (11 / 100) ψ u ∧ rowConcAt (11 / 100) ψ (u + u)) :
    49 / 625 + 1 / 200000 ≤ purity ψ := by
  refine multi_line_of_rowConc (by norm_num) ψ hn U (card_pos.mp (by omega)) hU0 hdisj hconc ?_
  rw [hcard]
  push_cast
  intro s t cv H caseH
  rcases caseH with rfl | rfl
  · linarith only [sq_nonneg (s + (811 / 12660) * cv - (2491 / 31650)),
      sq_nonneg (t - (63 / 4220) * cv + (3 / 10550)),
      sq_nonneg (cv - (3780598 / 42048895))]
  · linarith only [sq_nonneg (s - (11 / 400) * t + (167 / 2400) * cv - (389 / 4800)),
      sq_nonneg (t - (11363 / 1012074) * cv + (121 / 2024148)),
      sq_nonneg (cv - (11705147 / 133961812))]

lemma linearPhase (a : F2) (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x)
    (p : ZMod 5 → ℂ) (h : ∀ j, ‖p j‖ = 1)
    (ψ : F2 → ℂ) (hp : ∀ x, ψ x = (m x : ℂ) * p (dot a x))
    (u : F2) (hu : dot a u = 0) : phaseLine ψ u := by
  intro w _
  refine ⟨1, norm_one, fun x => ?_⟩
  have e (j : ZMod 5) : p j * star (p j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', h]
    simp
  have hadd (y : F2) : dot a (y + u) = dot a y := by
    simp only [dot, Fin.sum_univ_two, Pi.add_apply] at hu ⊢
    linear_combination hu
  let t := m (x + w + u) * m (x + w) * m (x + u) * m x
  have ht : 0 ≤ t := mul_nonneg (mul_nonneg (mul_nonneg (hm _) (hm _)) (hm _)) (hm _)
  have hx : term ψ u w x = (t : ℂ) := by
    unfold term t
    simp only [hp, hadd, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    have e1 := e (dot a (x + w))
    have e2 := e (dot a x)
    rw [Complex.star_def] at e1 e2
    conv_rhs =>
      rw [← one_mul (((m (x + w + u) : ℂ) * _) * _ * _), ← e1,
        ← one_mul ((p _ * _) * _), ← e2]
    ring
  rw [hx, one_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.ofReal_re]
  exact mul_le_of_le_one_left ht (Real.sqrt_le_iff.mpr (by norm_num))

/-- Any state whose phase depends only on `dot a x` (`a ≠ 0`) obeys `purity ψ ≥ 49/625 + 1/50000`,
generalizing `QuquintPeak.arbitrary_rows` to all six linear foliations of `(ℤ/5ℤ)²`. -/
theorem arbitrary_linear (a : F2) (ha : a ≠ 0) (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x)
    (p : ZMod 5 → ℂ) (h : ∀ j, ‖p j‖ = 1)
    (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hp : ∀ x, ψ x = (m x : ℂ) * p (dot a x)) :
    49 / 625 + 1 / 50000 ≤ purity ψ := by
  let u : F2 := ![a 1, -a 0]
  have hu : u ≠ 0 := by
    intro e
    apply ha
    funext i
    fin_cases i
    · have := congrFun e 1; simp [u] at this; exact this
    · have := congrFun e 0; simp [u] at this; exact this
  have hdu : dot a u = 0 := by
    simp [dot, u, Fin.sum_univ_two]
    ring
  have hdu2 : dot a (u + u) = 0 := by
    simp only [dot, Fin.sum_univ_two, Pi.add_apply] at hdu ⊢
    linear_combination 2 * hdu
  exact sectors ψ hn hu (linearPhase a m hm p h ψ hp u hdu)
    (linearPhase a m hm p h ψ hp (u + u) hdu2)

end
end QuquintGeneral
