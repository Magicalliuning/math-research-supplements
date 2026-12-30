import Dense

/-!
# A count on the fibbinary scale and a necessary deficit for an omission

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
An alternative exact static criterion for A266191 R1.H2.
-/

namespace Odd266.Fiber
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H2_R1
open Classical

def observed (x : ℕ) : Prop := ∃ i : ℕ, 1 ≤ i ∧ a i = x

def ThinHoles (C : ℕ → Prop) := ∀ H : ℕ, 0 < H → ∀ B : ℕ,
  ∃ N : ℕ, B + (holes C (H*N)).card < (words N).card

lemma sat_actual : Saturated observed ↔ OMA.R_oeis_a266191_R1_H2_R1.H2 := by
  constructor
  · intro h t ht hun y hy hf
    refine h t ht ?_ y hy hf
    intro B
    obtain ⟨i,hi,ho,hl,hx⟩ := hun B
    exact ⟨a i,hl,ho,⟨i,hi,rfl⟩,hx⟩
  · intro h t ht hun y hy hf
    refine h t ht ?_ y hy hf
    intro B
    obtain ⟨x,hl,ho,⟨i,hi,rfl⟩,hx⟩ := hun B
    exact ⟨i,hi,ho,hl,hx⟩

/-- A missing compatible value under saturation forces essentially a
whole arithmetic fiber to be absent from the set. -/
theorem deficit {C : ℕ → Prop} (hs : Saturated C) {t y : ℕ}
    (ht : 0 < t) (hy : Odd y) (hf : IsFibbinary (y*t)) (hm : ¬ C y) :
    ∃ H B : ℕ, 0 < H ∧ ∀ N : ℕ, (words N).card ≤ B + (holes C (H*N)).card := by
  have hnot : ¬ (∀ B : ℕ, ∃ x : ℕ, B < x ∧ Odd x ∧ C x ∧ IsFibbinary (x*t)) :=
    fun h => hm (hs t ht h y hy hf)
  push Not at hnot
  obtain ⟨B,hB⟩ := hnot
  obtain ⟨H,hH,hf'⟩ := fiber_lower ht
  refine ⟨H,B+1,hH,fun N => ?_⟩
  have hsub : fiber t (H*N) ⊆ Finset.range (B+1) ∪ holes C (H*N) := by
    intro x hx
    obtain ⟨hr,ho,hf⟩ := Finset.mem_filter.mp hx
    rcases le_or_gt x B with h | h
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,ho,fun hc => hB x h ho hc hf⟩)
  have hh := (hf' N).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  rwa [Finset.card_range] at hh

lemma full {C : ℕ → Prop} (hs : Saturated C) (hl : ThinHoles C) (y : ℕ) (hy : Odd y) :
    C y := by
  obtain ⟨p,_,ho,hf,he⟩ := Reflect.suffix y hy 0 0
  obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero (by simpa using he : p%y=0)
  have ht := Nat.pos_of_mul_pos_left ho.pos
  by_contra hm
  obtain ⟨H,B,hH,hb⟩ := deficit hs ht hy hf hm
  obtain ⟨N,hN⟩ := hl H hH B
  exact hN.not_ge (hb N)

lemma unbounded (x : ℕ) : ∃ N, x < (words N).card := by
  let f := fun i : ℕ => 2^i
  have h : (Finset.range (x+1)).image f ⊆ words (2^(x+1)) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have h₁ : IsFibbinary 1 := by unfold IsFibbinary;decide
    have hf : IsFibbinary (f j) := by simpa [f] using (fib_scale 1 j).mpr h₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pow_lt_pow_right
      (by decide : 1 < 2) (Finset.mem_range.mp hj)),hf⟩
  have hh := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide : (1:ℕ)<2)),
    Finset.card_range] at hh
  exact ⟨_,hh⟩

theorem exact_criterion :
    OMA.R_oeis_a266191_R1.H2 ↔
    OMA.R_oeis_a266191_R1_H2_R1.H2 ∧ ThinHoles observed := by
  constructor
  · intro h
    refine ⟨(necessary h).2,fun H _ B => ?_⟩
    obtain ⟨N,hN⟩ := unbounded B
    have he : holes observed (H*N) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,ho,hm⟩ := Finset.mem_filter.mp hx
      exact hm (h x ho.pos ho)
    exact ⟨N,by rwa [he,Finset.card_empty,add_zero]⟩
  · rintro ⟨hs,hl⟩ y _ hy
    exact full (sat_actual.mpr hs) hl y hy

end Odd266.Fiber
