import OneParameter

noncomputable section
namespace Clone2.Quartic

/-- Project the vertex of a monic quadratic onto the interval. -/
theorem supporting_square (a b l h : ℝ) (hl : l ≤ h)
    (hn : ∀ t : ℝ, l ≤ t → t ≤ h → 0 ≤ t^2 + a*t + b) :
    ∃ r, l ≤ r ∧ r ≤ h ∧ ∀ t : ℝ, l ≤ t → t ≤ h → (t-r)^2 ≤ t^2 + a*t + b := by
  by_cases ha : 0 ≤ 2*l+a
  · refine ⟨l,le_rfl,hl,fun t ht _ => ?_⟩
    linarith only [hn l le_rfl hl,mul_nonneg ha (sub_nonneg.mpr ht)]
  by_cases hb : 2*h+a ≤ 0
  · refine ⟨h,hl,le_rfl,fun t _ ht => ?_⟩
    linarith only [hn h hl le_rfl,mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.mpr ht)]
  have h1 : l ≤ -a/2 := by linarith
  have h2 : -a/2 ≤ h := by linarith
  exact ⟨_,h1,h2,fun t _ _ => by linarith only [hn _ h1 h2]⟩

theorem parameter {s : ℝ} (hs : 2 < s) (a b : ℝ)
    (hn : ∀ x : ℝ, -2 ≤ x → x ≤ 2 → 0 ≤ 1+a*(s-x)+b*(s-x)^2) :
    ∃ r, 1/(s+2) ≤ r ∧ r ≤ 1/(s-2) ∧ ∀ x : ℝ, -2 ≤ x → x ≤ 2 →
      (1-r*(s-x))^2 ≤ 1+a*(s-x)+b*(s-x)^2 := by
  have hp : 0 < s-2 := by linarith
  have hq : 0 < s+2 := by linarith
  have hl := one_div_le_one_div_of_le hp (show s-2 ≤ s+2 by linarith)
  have hh (t : ℝ) (ht : 1/(s+2) ≤ t) (ht' : t ≤ 1/(s-2)) : 0 ≤ t^2 + a*t + b := by
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    rw [div_le_iff₀ hq] at ht
    rw [le_div_iff₀ hp] at ht'
    have h1 : -2 ≤ s-1/t := by
      rw [le_sub_comm, div_le_iff₀ ht0]; linarith
    have h2 : s-1/t ≤ 2 := by
      rw [sub_le_comm, le_div_iff₀ ht0]; linarith
    have h := hn _ h1 h2
    rw [sub_sub_cancel] at h
    field_simp at h
    linarith
  obtain ⟨r,hr,hr',he⟩ := supporting_square a b _ _ hl hh
  refine ⟨r,hr,hr',fun x hx hx' => ?_⟩
  have h0 : 0 < s-x := by linarith
  have h := he (1/(s-x)) (one_div_le_one_div_of_le h0 (by linarith))
    (one_div_le_one_div_of_le hp (by linarith))
  field_simp at h
  linarith

theorem anchored {s : ℝ} (hs : 2 < s) (a b : ℝ)
    (hn : ∀ x : ℝ, -2 ≤ x → x ≤ 2 → 0 ≤ 1+a*(s-x)+b*(s-x)^2) :
    ∃ r, 1/(s+2) ≤ r ∧ r ≤ 1/(s-2) ∧ ∀ x : ℝ, -2 ≤ x → x ≤ 2 →
      num s r x ≤ s^2-3+s*x+x^2+loss x*(a+b*(s-x)) := by
  obtain ⟨r,hr,hr',he⟩ := parameter hs a b hn
  refine ⟨r,hr,hr',fun x hx hx' => ?_⟩
  have hp : 0 < s-x := by linarith
  unfold num
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ loss x from
    mul_nonneg (sub_nonneg.mpr hx') (sq_nonneg _))
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [he x hx hx']

end Clone2.Quartic
