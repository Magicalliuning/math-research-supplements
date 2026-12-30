import normal.Shape

/-! Realization in the same degree and removal of forced interior contacts. -/
noncomputable section
namespace Clone2.Normal
open Polynomial Set
variable {l r y : ℝ} {n : ℕ} {f : ℝ → ℝ}

theorem Shape.polynomial (h : Shape l r n f) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.eval 0 = 1 ∧ ∀ t, p.eval t = f t := by
  have root (u : ℝ) : (1 - C u⁻¹ * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  induction h with
  | unit => exact ⟨1,by simp⟩
  | right =>
    refine ⟨1 - C r⁻¹ * X,root r,by simp,fun t => ?_⟩
    simp [div_eq_inv_mul]
  | @pair n f c _ _ ih =>
    obtain ⟨p,hp,h0,he⟩ := ih
    refine ⟨(1-C c⁻¹*X)^2*p,?_,by simp [h0],fun t => ?_⟩
    · apply natDegree_mul_le.trans
      rw [natDegree_pow]
      have := root c
      omega
    · simp [he,div_eq_inv_mul]

theorem Shape.realize (h : Shape l r n f) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t, t*p.eval t = 1+(t/l-1)*f t := by
  obtain ⟨p,hp,h0,he⟩ := h.polynomial
  let u := 1+(C l⁻¹*X-1)*p
  have hu : u.eval 0 = 0 := by simp [u,h0]
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr (show u.IsRoot 0 from hu))
  simp only [map_zero,sub_zero] at hq
  refine ⟨q,?_,?_⟩
  · by_cases hz : q = 0
    · simp [hz]
    have hd : u.natDegree ≤ n+1 := by
      apply (natDegree_add_le _ _).trans
      refine max_le (by simp) (natDegree_mul_le.trans ?_)
      have h1 : (C l⁻¹*X-1).natDegree ≤ 1 := (natDegree_sub_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      omega
    rw [hq,natDegree_mul X_ne_zero hz,natDegree_X] at hd
    omega
  · intro t
    simpa [u,he,div_eq_inv_mul] using congrArg (eval t) hq.symm

theorem Shape.remove (hl : 0 < l) (hy : y ∈ Ioo l r)
    (h : Shape l r n f) (hz : f y = 0) :
    ∃ m g, n = m+2 ∧ Shape l r m g ∧ ∀ t, f t = (1-t/y)^2*g t := by
  induction h with
  | unit => norm_num at hz
  | right =>
    have ht : 0 < 1-y/r := sub_pos.mpr ((div_lt_one ((hl.trans hy.1).trans hy.2)).mpr hy.2)
    exact False.elim (ht.ne' hz)
  | @pair n f c hc hf ih =>
    rcases mul_eq_zero.mp hz with he|he
    · have e := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
      have hc' : y = c := (div_eq_one_iff_eq (hl.trans_le hc.1).ne').mp e.symm
      subst c
      exact ⟨n,f,rfl,hf,fun _ => rfl⟩
    · obtain ⟨m,g,hm,hg,he'⟩ := ih he
      refine ⟨m+2,_,by omega,Shape.pair c hc hg,fun t => ?_⟩
      simp only [he']
      ring

theorem contact (hl : 0 < l) (hy : y ∈ Ioo l r) {p : ℝ[X]}
    (hn : p.natDegree ≤ n+2) (hp : ∀ t ∈ Icc l r, 1/t ≤ p.eval t)
    (he : p.eval y ≤ 1/y) :
    ∃ f, Shape l r n f ∧ ∀ t ∈ Icc l r,
      1/t ≤ (1+(t/l-1)*(1-t/y)^2*f t)/t ∧ (1+(t/l-1)*(1-t/y)^2*f t)/t ≤ p.eval t := by
  obtain ⟨u,hu,hu'⟩ := majorant hl (hy.1.trans hy.2) hn hp
  have hy' := hl.trans hy.1
  have h := hu' y ⟨hy.1.le,hy.2.le⟩
  have hz : u y = 0 := by
    have he' := (div_left_inj' hy'.ne').mp (le_antisymm (h.2.trans he) h.1)
    exact (mul_eq_zero.mp (show (y/l-1)*u y = 0 by linarith)).resolve_left
      (sub_pos.mpr ((one_lt_div hl).mpr hy.1)).ne'
  obtain ⟨m,g,hm,hg,hg'⟩ := hu.remove hl hy hz
  have hmn : m = n := by omega
  subst m
  refine ⟨g,hg,fun t ht => ?_⟩
  have hh := hu' t ht
  rw [hg',←mul_assoc] at hh
  exact hh

end Clone2.Normal
