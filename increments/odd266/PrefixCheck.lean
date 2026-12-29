import State

/-!
# Two actual A266191 states with identical compatibility and different successors
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The prefix is proved directly from https://oeis.org/A266191's defining rule.
-/

namespace Odd266.State
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def allowed (L : List ℕ) (x : ℕ) : Bool :=
  let v := x * L.getLastD 0 * L.dropLast.getLastD 0
  decide (0 < x ∧ x ∉ L ∧ v &&& (v >>> 1) = 0)

def test (L : List ℕ) (x : ℕ) : Bool :=
  allowed L x && (List.range x).all (fun y => !(allowed L y))

lemma replay {L : List ℕ} {x : ℕ} (h : test L x = true) : next L = x := by
  let S := {m : ℕ | 0 < m ∧ m ∉ L ∧ IsFibbinary (m * L.getLastD 0 * L.dropLast.getLastD 0)}
  have iff (y : ℕ) : allowed L y = true ↔ y ∈ S := by
    unfold allowed S IsFibbinary
    simp only [decide_eq_true_eq,Set.mem_ofPred_eq]
  obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp h
  have hm := (iff x).mp hx
  have hn : next L ∈ S := Nat.sInf_mem ⟨x,hm⟩
  apply le_antisymm (Nat.sInf_le hm)
  by_contra! hlt
  have hf := List.all_eq_true.mp hs (next L) (List.mem_range.mpr hlt)
  simp [(iff _).mpr hn] at hf

lemma stage0 : terms 0 = [1, 2, 3] := by
  rfl
lemma stage1 : terms 1 = [1, 2, 3, 6] := by
  have h : next [1, 2, 3] = 6 := replay (by decide +kernel)
  rw [terms,stage0,h];rfl
lemma stage2 : terms 2 = [1, 2, 3, 6, 4] := by
  have h : next [1, 2, 3, 6] = 4 := replay (by decide +kernel)
  rw [terms,stage1,h];rfl
lemma stage3 : terms 3 = [1, 2, 3, 6, 4, 7] := by
  have h : next [1, 2, 3, 6, 4] = 7 := replay (by decide +kernel)
  rw [terms,stage2,h];rfl
lemma stage4 : terms 4 = [1, 2, 3, 6, 4, 7, 12] := by
  have h : next [1, 2, 3, 6, 4, 7] = 12 := replay (by decide +kernel)
  rw [terms,stage3,h];rfl
lemma stage5 : terms 5 = [1, 2, 3, 6, 4, 7, 12, 8] := by
  have h : next [1, 2, 3, 6, 4, 7, 12] = 8 := replay (by decide +kernel)
  rw [terms,stage4,h];rfl
lemma stage6 : terms 6 = [1, 2, 3, 6, 4, 7, 12, 8, 11] := by
  have h : next [1, 2, 3, 6, 4, 7, 12, 8] = 11 := replay (by decide +kernel)
  rw [terms,stage5,h];rfl
lemma stage7 : terms 7 = [1, 2, 3, 6, 4, 7, 12, 8, 11, 15] := by
  have h : next [1, 2, 3, 6, 4, 7, 12, 8, 11] = 15 := replay (by decide +kernel)
  rw [terms,stage6,h];rfl
lemma stage8 : terms 8 = [1, 2, 3, 6, 4, 7, 12, 8, 11, 15, 16] := by
  have h : next [1, 2, 3, 6, 4, 7, 12, 8, 11, 15] = 16 := replay (by decide +kernel)
  rw [terms,stage7,h];rfl
lemma stage9 : terms 9 = [1, 2, 3, 6, 4, 7, 12, 8, 11, 15, 16, 22] := by
  have h : next [1, 2, 3, 6, 4, 7, 12, 8, 11, 15, 16] = 22 := replay (by decide +kernel)
  rw [terms,stage8,h];rfl
lemma stage10 : terms 10 = [1, 2, 3, 6, 4, 7, 12, 8, 11, 15, 16, 22, 24] := by
  have h : next [1, 2, 3, 6, 4, 7, 12, 8, 11, 15, 16, 22] = 24 := replay (by decide +kernel)
  rw [terms,stage9,h];rfl

lemma level_three (m : ℕ) (h : 12 ∈ terms m) (h' : 24 ∉ terms m) : level m 3 = 3 := by
  have h2 := (levels (u := 3) (j := 2) (m := m) (by decide)).mp h
  have h3 : ¬ 3 < level m 3 := fun he => h' ((levels (by decide : 0 < 3)).mpr he)
  omega

lemma same_tests (u : ℕ) : admissible u 6 ↔ admissible u 9 := by
  unfold admissible
  rw [stage6,stage9]
  change IsFibbinary (u * 11 * 8) ↔ IsFibbinary (u * 22 * 16)
  rw [show u * 22 * 16 = 2^2*(u*11*8) by ring,fibbinary_pow_two_mul_iff]

lemma next_values : a 10 = 15 ∧ a 13 = 24 := by
  have h1 : a 10 = next (terms 6) := at_stage 6
  have h2 : a 13 = next (terms 9) := at_stage 9
  rw [h1,h2,stage6,stage9]
  exact ⟨replay (by decide +kernel),replay (by decide +kernel)⟩

theorem collision :
    6%3 = (9:ℕ)%3 ∧ level 6 3 = 3 ∧ level 9 3 = 3 ∧
    (∀ u : ℕ, admissible u 6 ↔ admissible u 9) ∧
    15 ∉ terms 6 ∧ 15 ∈ terms 9 ∧ 24 ∉ terms 9 ∧
    admissible 24 6 ∧ a 10 = 15 ∧ a 13 = 24 := by
  have ha : admissible 24 6 := by
    unfold admissible IsFibbinary
    rw [stage6]
    decide +kernel
  exact ⟨rfl,level_three 6 (by rw [stage6];decide) (by rw [stage6];decide),
    level_three 9 (by rw [stage9];decide) (by rw [stage9];decide),
    same_tests,by rw [stage6];decide,by rw [stage9];decide,
    by rw [stage9];decide,ha,next_values⟩

theorem no_decoder (g : ℕ → ℕ → (ℕ → Prop) → ℕ) :
    ¬ ∀ m : ℕ, g (m%3) (level m 3) (fun x => admissible x m) = a (m+4) := by
  intro h
  have hx := h 6
  have hy := h 9
  have he : (fun x => admissible x 6) = (fun x => admissible x 9) :=
    funext (fun x => propext (same_tests x))
  rw [he,collision.2.1] at hx
  rw [collision.2.2.1] at hy
  have hh : a 10 = a 13 := hx.symm.trans hy
  rw [next_values.1,next_values.2] at hh
  omega

end Odd266.State
