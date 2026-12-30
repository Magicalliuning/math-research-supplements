import Threshold

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d k : ℕ} {K : Set (V d)} {A : Finset (V d)} {g : V d → ℝ}

/-- The large set is simultaneous for all choices of the prefix. -/
def PairFree (k : ℕ) (K : Set (V d)) (P B : Set (V d)) : Prop :=
  ∀ p : Fin k → V d, (∀ i, p i ∈ P) → ∀ x ∈ B, remainder K p - x ∉ B

lemma Gap.round (hk : IsConvexBody K) (hd : 0 < d) (hA : InteriorSimplex K A)
    (h : Gap (k+2) K A g) :
    ∃ B : Set (V d), IsCompact B ∧ (A : Set (V d)) ⊆ B ∧ B ⊆ K ∧
      1 - 1 / ((k+2:ℕ):ℝ) < (uniformOn K).real B ∧ PairFree k K A B := by
  obtain ⟨f,hf,hn,hcol⟩ := hA.colour hd k
  have hp := uniformOn_probability hk
  have hfn : ∀ᵐ x ∂uniformOn K, f x ≠ 0 := by
    have hz : ∀ᵐ x ∂volume.restrict K, f x ≠ 0 := ae_restrict_of_ae hn
    rw [ae_iff,uniformOn,Measure.smul_apply,ae_iff.mp hz,smul_zero]
  obtain ⟨m,hm,hb,hmin⟩ := h.minimum hk
  let n : ℝ := ((k+2:ℕ):ℝ)
  have hn' : 0 < n := by unfold n; positivity
  have hu : (∫ y, g y ∂uniformOn K) < m * (1/n) := by
    rw [uniformOn,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      ← Measure.real_def,← div_eq_inv_mul,div_lt_iff₀ (body_real_pos hk)]
    rw [← mul_div_assoc, mul_one,div_mul_eq_mul_div,lt_div_iff₀ hn',mul_comm]
    exact hb
  obtain ⟨t,ht,hl⟩ := threshold_choice hm hf h.cont hfn h.nn (int_on_body hk h.cont) hu
  let S := selected f g m t
  have hS : MeasurableSet S := (selected_open hf h.cont _ _).measurableSet
  have hs : 1 - 1 / n < (uniformOn K).real (S ∩ K) := by
    have he : (S ∩ K : Set (V d)) =ᵐ[uniformOn K] S := by
      filter_upwards [uniformOn_ae hk.1] with x hx
      exact propext (show x ∈ S ∩ K ↔ x ∈ S by simp [hx])
    rwa [measureReal_congr he]
  have hn1 : 1 ≤ n := by unfold n; exact_mod_cast (by omega : 1 ≤ k+2)
  have hpos := sub_nonneg.mpr ((div_le_one hn').mpr hn1)
  obtain ⟨D,hD,hDc,hDl⟩ := (hS.inter hk.1.measurableSet).exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal hpos (measure_ne_top (uniformOn K) (S ∩ K))).mpr hs)
  let B := D ∪ (A : Set (V d))
  have hbK : B ⊆ K := union_subset (hD.trans inter_subset_right) hA.contact.inside
  have hlo : 1 - 1/n < (uniformOn K).real D :=
    (ENNReal.ofReal_lt_iff_lt_toReal hpos (measure_ne_top _ _)).mp hDl
  refine ⟨B,hDc.union A.finite_toSet.isCompact,subset_union_right,hbK,
    hlo.trans_le (measureReal_mono subset_union_left),?_⟩
  have hcost (x) (hx : x ∈ B) :
      g x = 0 ∨ (0 < f x ∧ g x < t) ∨ (f x < 0 ∧ g x < m - t) := by
    rcases hx with hx|hx
    · exact Or.inr (hD hx).1
    · exact Or.inl (h.vanish x hx).self_of_nhds
  intro p hp x hx hy
  let y := remainder K p - x
  have hpair : m ≤ g x + g y := by
    have he := hmin _ (pair_completion (K := K) (p := p) (fun i => hA.contact.inside (hp i))
      (x := x) ⟨hbK hx,hbK hy⟩)
    rw [Fin.sum_univ_add] at he
    simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,fun i => (h.vanish _ (hp i)).self_of_nhds,Finset.sum_const_zero,zero_add] at he
    exact he
  have he : f y = -f x := hcol p hp x
  rcases hcost x hx with h₁|h₁ <;> rcases hcost y hy with h₂|h₂
  · linarith
  · rcases h₂ with ⟨_,hl⟩|⟨_,hl⟩ <;> linarith [ht.1,ht.2]
  · rcases h₁ with ⟨_,hl⟩|⟨_,hl⟩ <;> linarith [ht.1,ht.2]
  · exact (selected_pair (f := f) (g := g) (m := m) (t := t) h₁ h₂ he).not_ge hpair

end Wang
