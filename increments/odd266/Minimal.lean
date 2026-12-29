import Rank

/-!
# A266191. It suffices to check one opportunity for each moving minimum
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The opportunity concerns only compatibility with an actual adjacent
pair. It does not specify the next winner.
-/

namespace Odd266.State
open Classical
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def Minimal (m x : ℕ) : Prop :=
  0 < x ∧ x ∉ terms m ∧ ∀ y : ℕ, 0 < y → y < x → y ∈ terms m

lemma minimal_offer {m x : ℕ} (h : Minimal m x) :
    x = offer m (Count.core x) := by
  have hu := (Count.core_odd h.1).pos
  have hf := gap_free (terms m) hu
  have hl : level m (Count.core x) ≤ padicValNat 2 x :=
    le_of_not_gt (fun hh => h.2.1 ((recover_inventory h.1 m).mpr hh))
  exact le_antisymm (le_of_not_gt (fun hh =>
    hf (h.2.2 _ (by positivity) hh)))
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hl)).trans_eq
      (Count.core_spec _).symm)

lemma minimal_rank {m x : ℕ} (h : Minimal m x) : rank m x = 0 := by
  have he : blockers m x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hl,hp,hf,_⟩ := Finset.mem_filter.mp hy
    exact hf (h.2.2 y hp (Finset.mem_range.mp hl))
  rw [rank,he,Finset.card_empty]

lemma next_opportunity {m x i : ℕ} (h : Minimal m x)
    (hi : m ≤ i) (ht : admissible (Count.core x) i) : x ∈ terms (i+1) := by
  have hx : admissible x i := by
    have hl := (scaled _ (padicValNat 2 x) _).mpr ht
    rwa [← Count.core_spec] at hl
  apply force (m := m) h.1 (by omega) {i}
  · intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨hi,by omega,hx⟩
  · rw [minimal_rank h,Finset.card_singleton]
    omega

/-- This statement does not ask for arbitrarily late successes for a
fixed u. The target changes with m. No conclusion of the greedy step
is included in the hypothesis. -/
theorem minimal_iff :
    ((∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
     (∀ x : ℕ, 1 ≤ x → ∃ i : ℕ, 1 ≤ i ∧ a i = x)) ↔
    ∀ m x : ℕ, Minimal m x → ∃ i : ℕ, m ≤ i ∧ admissible (Count.core x) i := by
  constructor
  · intro h m x hx
    obtain ⟨i,hi,_,ht⟩ := (permutation_iff.mp h _ (Count.core_odd hx.1)) m
    rw [terms_getLastD,terms_dropLast_getLastD] at ht
    exact ⟨i,hi,by unfold admissible;rwa [terms_getLastD,terms_dropLast_getLastD]⟩
  intro h
  have hall (t : ℕ) : ∃ m : ℕ, ∀ x : ℕ, 1 ≤ x → x ≤ t → x ∈ terms m := by
    induction t with
    | zero => exact ⟨0,by intros;omega⟩
    | succ t ih =>
      obtain ⟨m,hm⟩ := ih
      have hnew : ∃ j : ℕ, m ≤ j ∧ t+1 ∈ terms j := by
        by_cases he : t+1 ∈ terms m
        · exact ⟨m,le_rfl,he⟩
        have hmin : Minimal m (t+1) :=
          ⟨by omega,he,fun y hy hlt => hm y hy (by omega)⟩
        obtain ⟨i,hi,hf⟩ := h m _ hmin
        exact ⟨i+1,by omega,next_opportunity hmin hi hf⟩
      obtain ⟨j,hj,hnew⟩ := hnew
      refine ⟨j,fun x hx hxt => ?_⟩
      rcases hxt.eq_or_lt with he|hlt
      · rwa [he]
      · exact prefix_le hj (hm x hx (by omega))
  refine ⟨injection, fun x hx => ?_⟩
  obtain ⟨m,hm⟩ := hall x
  obtain ⟨i,hi,_,he⟩ := mem_terms_iff_exists_a.mp (hm x hx le_rfl)
  exact ⟨i,hi,he⟩

end Odd266.State
