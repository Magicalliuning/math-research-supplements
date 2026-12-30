import Ray

/-! Fixed-order elimination under an explicit five-evaluation hypothesis.
The four rotations adapt the closing argument in the BadoMatchingGraph
draft by Liuning Peng with Antigravity. Revised with OpenAI Codex (GPT-6).
-/
namespace ForestStability
open SimpleGraph

def IncidentRay (W : Type) [Fintype W] [DecidableEq W] : Prop :=
  ∀ (w : Sym2 W → ℝ), (∀ g, 0 ≤ w g) →
    ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    w s(a,b) = 0 → w s(c,d) = 0 → 0 < w s(a,c) → 0 < w s(a,d) →
    ∃ z r : ℝ, 0 < z ∧ 0 < r ∧
      RayCheck (fun t => gap (turn w s(a,c) s(a,d) z r t) s(a,b) s(c,d))

variable {W : Type} [Fintype W] [DecidableEq W]
set_option maxHeartbeats 900000 in
theorem fixedOrder (localCheck : IncidentRay W)
    (w : Sym2 W → ℝ) (hw : ∀ g, 0 ≤ w g)
    (t₀ t₁ t₂ t₃ : W)
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h03 : t₀ ≠ t₃)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (hw01 : w s(t₀, t₁) = 0) (hw23 : w s(t₂, t₃) = 0)
    (hviol : wZ w {s(t₀, t₁)} * wZ w {s(t₂, t₃)} < wZ w ∅ * wZ w {s(t₀, t₁), s(t₂, t₃)}) :
    ∃ w' : Sym2 W → ℝ, (∀ g, 0 ≤ w' g) ∧
      w' s(t₀, t₁) = 0 ∧ w' s(t₂, t₃) = 0 ∧
      w' s(t₀, t₂) * w' s(t₀, t₃) = 0 ∧
      w' s(t₁, t₂) * w' s(t₁, t₃) = 0 ∧
      w' s(t₀, t₂) * w' s(t₁, t₂) = 0 ∧
      w' s(t₀, t₃) * w' s(t₁, t₃) = 0 ∧
      wZ w' {s(t₀, t₁)} * wZ w' {s(t₂, t₃)} < wZ w' ∅ * wZ w' {s(t₀, t₁), s(t₂, t₃)} := by
  -- Helper: one elimination step at any terminal `(a, b, c, d)` shrinks ONLY `s(a, c), s(a, d)` without creating new nonzeros!
  have hstep_gen : ∀ (w_in : Sym2 W → ℝ), (∀ g, 0 ≤ w_in g) →
      ∀ (a b c d : W), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      w_in s(a, b) = 0 → w_in s(c, d) = 0 →
      wZ w_in {s(a, b)} * wZ w_in {s(c, d)} < wZ w_in ∅ * wZ w_in {s(a, b), s(c, d)} →
      ∃ w_out : Sym2 W → ℝ, (∀ g, 0 ≤ w_out g) ∧
        (∀ g, w_in g = 0 → w_out g = 0) ∧
        w_out s(a, c) * w_out s(a, d) = 0 ∧
        wZ w_out {s(a, b)} * wZ w_out {s(c, d)} < wZ w_out ∅ * wZ w_out {s(a, b), s(c, d)} := by
    intro w_in hw_in a b c d hab hac had hbc hbd hcd hwab hwcd hv
    by_cases h1 : w_in s(a, c) = 0
    · exact ⟨w_in, hw_in, fun _ h => h, by rw [h1, zero_mul], hv⟩
    · by_cases h2 : w_in s(a, d) = 0
      · exact ⟨w_in, hw_in, fun _ h => h, by rw [h2, mul_zero], hv⟩
      · have hpos1 : 0 < w_in s(a, c) := lt_of_le_of_ne (hw_in _) (Ne.symm h1)
        have hpos2 : 0 < w_in s(a, d) := lt_of_le_of_ne (hw_in _) (Ne.symm h2)
        obtain ⟨z,r,hz₀,hr₀,hc⟩ := localCheck w_in hw_in a b c d hab hac had hbc hbd hcd
          hwab hwcd hpos1 hpos2
        have neq : s(a,c) ≠ s(a,d) := by simp [hcd,had]
        obtain ⟨x',y',hx',_,hy',_,hz,negative⟩ := deleteOne w_in s(a,b) s(c,d) s(a,c) s(a,d)
          (by simp [hac]) (by simp [had]) neq z r hz₀ hr₀ hpos1 hpos2 hc (sub_neg.mpr hv)
        have hv' := sub_neg.mp negative
        let w_out := Function.update (Function.update w_in s(a, c) x') s(a, d) y'
        have hac_ne_ad : s(a, c) ≠ s(a, d) := fun e => by
          rcases Sym2.eq_iff.mp e with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hcd h; exact had h]
        refine ⟨w_out, fun g => ?_, fun g hg => ?_, ?_, hv'⟩
        · dsimp [w_out]; by_cases e1 : g = s(a, d)
          · simp [e1, hy']
          · by_cases e2 : g = s(a, c)
            · subst g
              simpa only [Function.update_of_ne hac_ne_ad,Function.update_self] using hx'
            · simpa only [Function.update_of_ne e1, Function.update_of_ne e2] using hw_in g
        · dsimp [w_out]
          have hne1 : g ≠ s(a, d) := fun e => h2 (e ▸ hg)
          have hne2 : g ≠ s(a, c) := fun e => h1 (e ▸ hg)
          simp [hne1, hne2, hg]
        · have hx_out : w_out s(a, c) = x' := by simp [w_out, hac_ne_ad]
          have hy_out : w_out s(a, d) = y' := by simp [w_out]
          rw [hx_out, hy_out]; rcases hz with rfl | rfl <;> simp
  -- Step 1: eliminate at `t₀` (`s(t₀, t₂) * s(t₀, t₃) = 0`)
  obtain ⟨w₁, hw₁, hpres₁, hm0, hv₁⟩ :=
    hstep_gen w hw t₀ t₁ t₂ t₃ h01 h02 h03 h12 h13 h23 hw01 hw23 hviol
  -- Step 2: eliminate at `t₁` (`s(t₁, t₂) * s(t₁, t₃) = 0`), swapping `t₀ ↔ t₁`!
  have hv₁' : wZ w₁ {s(t₁, t₀)} * wZ w₁ {s(t₂, t₃)} < wZ w₁ ∅ * wZ w₁ {s(t₁, t₀), s(t₂, t₃)} := by
    simpa only [show s(t₁,t₀) = s(t₀,t₁) from Sym2.eq_swap] using hv₁
  obtain ⟨w₂, hw₂, hpres₂, hm1, hv₂'⟩ :=
    hstep_gen w₁ hw₁ t₁ t₀ t₂ t₃ h01.symm h12 h13 h02 h03 h23
      (by simpa only [show s(t₁,t₀) = s(t₀,t₁) from Sym2.eq_swap] using hpres₁ _ hw01) (hpres₁ _ hw23) hv₁'
  have hv₂ : wZ w₂ {s(t₀, t₁)} * wZ w₂ {s(t₂, t₃)} < wZ w₂ ∅ * wZ w₂ {s(t₀, t₁), s(t₂, t₃)} := by
    simpa only [show s(t₁,t₀) = s(t₀,t₁) from Sym2.eq_swap] using hv₂'
  -- Step 3: eliminate at `t₂` (`s(t₂, t₀) * s(t₂, t₁) = 0`), swapping `(t₀, t₁) ↔ (t₂, t₃)`!
  have hpair_comm : ({s(t₂, t₃), s(t₀, t₁)} : Set (Sym2 W)) = {s(t₀, t₁), s(t₂, t₃)} := Set.pair_comm _ _
  have hv₂'' : wZ w₂ {s(t₂, t₃)} * wZ w₂ {s(t₀, t₁)} < wZ w₂ ∅ * wZ w₂ {s(t₂, t₃), s(t₀, t₁)} := by
    rw [hpair_comm, mul_comm (wZ w₂ {s(t₂, t₃)})]; exact hv₂
  obtain ⟨w₃, hw₃, hpres₃, hm2, hv₃'⟩ :=
    hstep_gen w₂ hw₂ t₂ t₃ t₀ t₁ h23 h02.symm h12.symm h03.symm h13.symm h01
      (hpres₂ _ (hpres₁ _ hw23)) (hpres₂ _ (hpres₁ _ hw01)) hv₂''
  -- Step 4: eliminate at `t₃` (`s(t₃, t₀) * s(t₃, t₁) = 0`), swapping `t₂ ↔ t₃`!
  have hv₃'' : wZ w₃ {s(t₃, t₂)} * wZ w₃ {s(t₀, t₁)} < wZ w₃ ∅ * wZ w₃ {s(t₃, t₂), s(t₀, t₁)} := by
    simpa only [show s(t₃,t₂) = s(t₂,t₃) from Sym2.eq_swap] using hv₃'
  obtain ⟨w₄, hw₄, hpres₄, hm3, hv₄'⟩ :=
    hstep_gen w₃ hw₃ t₃ t₂ t₀ t₁ h23.symm h03.symm h13.symm h02.symm h12.symm h01
      (by simpa only [show s(t₃,t₂) = s(t₂,t₃) from Sym2.eq_swap] using hpres₃ _ (hpres₂ _ (hpres₁ _ hw23)))
      (hpres₃ _ (hpres₂ _ (hpres₁ _ hw01))) hv₃''
  have hv₄ : wZ w₄ {s(t₀, t₁)} * wZ w₄ {s(t₂, t₃)} < wZ w₄ ∅ * wZ w₄ {s(t₀, t₁), s(t₂, t₃)} := by
    have h1 : wZ w₄ {s(t₂, t₃)} * wZ w₄ {s(t₀, t₁)} < wZ w₄ ∅ * wZ w₄ {s(t₂, t₃), s(t₀, t₁)} := by
      simpa [Sym2.eq_swap] using hv₄'
    rw [hpair_comm, mul_comm (wZ w₄ {s(t₂, t₃)})] at h1; exact h1
  refine ⟨w₄, hw₄,
    hpres₄ _ (hpres₃ _ (hpres₂ _ (hpres₁ _ hw01))),
    hpres₄ _ (hpres₃ _ (hpres₂ _ (hpres₁ _ hw23))),
    ?_, ?_, ?_, ?_, hv₄⟩
  · rcases mul_eq_zero.mp hm0 with h | h
    · rw [hpres₄ _ (hpres₃ _ (hpres₂ _ h)), zero_mul]
    · rw [hpres₄ _ (hpres₃ _ (hpres₂ _ h)), mul_zero]
  · rcases mul_eq_zero.mp hm1 with h | h
    · rw [hpres₄ _ (hpres₃ _ h), zero_mul]
    · rw [hpres₄ _ (hpres₃ _ h), mul_zero]
  · rcases mul_eq_zero.mp hm2 with h | h
    · rw [show s(t₀, t₂) = s(t₂, t₀) from Sym2.eq_swap, hpres₄ _ h, zero_mul]
    · rw [show s(t₁, t₂) = s(t₂, t₁) from Sym2.eq_swap, hpres₄ _ h, mul_zero]
  · simpa only [show s(t₃,t₀) = s(t₀,t₃) from Sym2.eq_swap, show s(t₃,t₁) = s(t₁,t₃) from Sym2.eq_swap] using hm3

end ForestStability
