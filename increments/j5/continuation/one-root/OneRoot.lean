import QuadraticProbe

/-! At the least feasible point of a finite closed quadratic system,
one can restrict to roots with nonnegative derivative. The sign before
the square root is fixed even when the leading coefficient is negative.
The proof only uses neighborhoods and an algebraic identity. -/
noncomputable section
open Set Filter
open scoped Topology Real
namespace Qutrit.QuadraticProbe

theorem left_valid {q : Quad} {x : ℝ} (h : 0 ≤ val q x)
    (hn : root q true ≠ x) : ∀ᶠ y : ℝ in 𝓝[<] x, 0 ≤ val q y := by
  rcases h.eq_or_lt with he|hp
  · have hz := he.symm
    unfold val at hz
    by_cases ha : q.a = 0
    · rw [ha,zero_mul,zero_add] at hz
      by_cases hb : q.b = 0
      · rw [hb,zero_mul,zero_add] at hz
        exact Eventually.of_forall fun y => by simp [val,ha,hb,hz]
      exfalso
      apply hn
      rw [root,if_pos ha,div_eq_iff hb]
      linarith only [hz]
    have hd : 2*q.a*x+q.b < 0 := by
      by_contra! hh
      apply hn
      have hq : q.b^2-4*q.a*q.c = (2*q.a*x+q.b)^2 := by
        linear_combination -4*q.a*hz
      rw [root,if_neg ha,hq,Real.sqrt_sq hh,div_eq_iff (mul_ne_zero (by norm_num) ha)]
      simp only [↓reduceIte]
      ring
    have hc : Continuous (fun y => q.a*(y+x)+q.b) := by fun_prop
    have hh : ∀ᶠ y : ℝ in 𝓝 x, q.a*(y+x)+q.b < 0 :=
      hc.continuousAt.eventually (eventually_lt_nhds (show q.a*(x+x)+q.b < 0 by linarith))
    have hl : ∀ᶠ y : ℝ in 𝓝[<] x, y < x := self_mem_nhdsWithin
    filter_upwards [hl,hh.filter_mono nhdsWithin_le_nhds] with y hy hq
    have hv := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.le) hq.le
    unfold val
    linarith only [hz,hv]
  have hc : Continuous (val q) := by unfold val;fun_prop
  exact ((hc.continuousAt.eventually (eventually_gt_nhds hp)).mono
    (fun _ hy => hy.le)).filter_mono nhdsWithin_le_nhds

variable {ι : Type*} [Finite ι]

theorem first_root {F : ι → Quad} {x : ℝ} (h : Good F x)
    (hm : ∀ y, Good F y → x ≤ y) : x = 0 ∨ ∃ i, root (F i) true = x := by
  rcases h.1.1.eq_or_lt with he|hp
  · exact Or.inl he.symm
  right
  by_contra! hn
  have hh : ∀ᶠ y : ℝ in 𝓝[<] x, ∀ i, 0 ≤ val (F i) y :=
    eventually_all.mpr fun i => left_valid (h.2 i) (hn i)
  have hl : ∀ᶠ y : ℝ in 𝓝[<] x, y < x := self_mem_nhdsWithin
  have hp' := (eventually_gt_nhds hp).filter_mono
    (show 𝓝[<] x ≤ 𝓝 x from nhdsWithin_le_nhds)
  obtain ⟨y,hy,h₁,h₂⟩ := (hl.and (hp'.and hh)).exists
  exact hy.not_ge (hm y ⟨⟨h₁.le,hy.le.trans h.1.2⟩,h₂⟩)

theorem one_root_iff (F : ι → Quad) :
    (∃ x, Good F x) ↔ Good F 0 ∨ ∃ i, Good F (root (F i) true) := by
  constructor
  · intro h
    obtain ⟨x,hx,hm⟩ := (good_compact F).exists_isMinOn h continuous_id.continuousOn
    rcases first_root hx (fun _ hy => hm hy) with he|⟨i,hi⟩
    · exact .inl (he ▸ hx)
    exact .inr ⟨i,by rwa [hi]⟩
  · rintro (h|⟨_,h⟩) <;> exact ⟨_,h⟩

#print axioms left_valid
#print axioms first_root
#print axioms one_root_iff
end Qutrit.QuadraticProbe
