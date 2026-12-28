import Mathlib.Tactic
namespace Erdos564AllWords
open Finset

/-- Empirical coverage of the good laws can be shared by all true laws. -/
theorem transfer {Law Sample Test : Type*} (eligible : Law → Prop)
    (realizes : Law → Test → Prop) (covers : Sample → Test → Prop)
    (hits : Sample → Prop) (tests : Finset Test)
    (approx : ∀ l, eligible l → ∃ s, hits s ∧ ∀ t, covers s t → realizes l t)
    (net : ∀ s, hits s → ∃ t ∈ tests, covers s t) :
    ∀ l, eligible l → ∃ t ∈ tests, realizes l t := by
  intro l hl
  obtain ⟨s,hs,h⟩ := approx l hl
  obtain ⟨t,ht,hst⟩ := net s hs
  exact ⟨t,ht,h t hst⟩

/-- A family of tests that works on every final restriction forces an
    earlier test to work on *all* its allowed restrictions. -/
theorem stop {State Test : Type*} (allowed : Test → State → State → Prop)
    (passes works : Test → State → Prop) (nested : State → State → Prop)
    (step : ∀ t u v, allowed t u v → nested v u)
    (trans : ∀ x y z, nested x y → nested y z → nested x z)
    (refl : ∀ x, nested x x)
    (persists : ∀ t u v, ¬passes t u → nested v u → ¬works t v)
    (tests : List Test) (start : State)
    (cover : ∀ v, nested v start → ∃ t ∈ tests, works t v) :
    ∃ t ∈ tests, ∃ u, nested u start ∧ ∀ v, allowed t u v → passes t v := by
  induction tests generalizing start with
  | nil => obtain ⟨_,h,_⟩ := cover start (refl start); simp at h
  | cons t ts ih =>
    by_cases h : ∀ v, allowed t start v → passes t v
    · exact ⟨t, List.mem_cons_self, start, refl _, h⟩
    push Not at h
    obtain ⟨v,hv,hfail⟩ := h
    have hvs := step t start v hv
    obtain ⟨i,hi,u,hu,hnext⟩ := ih v (by
      intro z hz
      obtain ⟨i,hi,good⟩ := cover z (trans _ _ _ hz hvs)
      rcases List.mem_cons.mp hi with rfl | ht
      · exact False.elim (persists _ _ _ hfail hz good)
      · exact ⟨i,ht,good⟩)
    exact ⟨i,List.mem_cons_of_mem _ hi,u,trans _ _ _ hu hvs,hnext⟩

/-- Same recorded word in the peeling argument. -/
theorem low_edges (n W K b D E : ℝ) (hn : 2 ≤ n) (hb : 0 < b)
    (hk : 0 < K) (hd : D = b*W/(8*K)) (count : W ≤ 2*n*K)
    (edges : E < n*D) : E < b*(n*(n-1)/2) := by
  have hD : D ≤ b*n/4 := by
    rw [hd, div_le_iff₀ (by positivity : 0 < 8*K)]
    nlinarith [mul_le_mul_of_nonneg_left count hb.le]
  have ht : D ≤ b*(n-1)/2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ n by linarith)]

/-- Avoid all previously allocated people when attaching a new block. -/
theorem reserve {X : Type*} [DecidableEq X] (S used : Finset X) (B : ℕ)
    (available : 2*B ≤ S.card) (past : used.card ≤ B) :
    B ≤ (S \ used).card := by
  have h : S ⊆ (S \ used) ∪ used := by
    intro x hx
    by_cases hy : x ∈ used
    · exact mem_union_right _ hy
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hy⟩)
  have h1 := card_le_card h
  have h2 := card_union_le (S \ used) used
  omega

#print axioms transfer
#print axioms stop
#print axioms low_edges
#print axioms reserve
end Erdos564AllWords
