import PairLift

/-!
# Exactly one legal intermediate choice in A266191
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The common-multiplier relation is the same one used in Rank.lean
to screen out impossible competitors.
-/

namespace Odd266.Graph
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.Count Odd266.State

def Clear (L : List ℕ) (u : ℕ) :=
  IsFibbinary ((lastPair L).1 * (lastPair L).2 * u)

def Door (L : List ℕ) (u : ℕ) := ∃ K, Step L K ∧ Clear K u

lemma price_view (L : List ℕ) {w : ℕ} (hw : Odd w) :
    lastPair (L ++ [price L w]) = ((lastPair L).2,w) := by
  have hlast : (L++[price L w]).getLastD 0 = price L w := by
    cases L <;> simp [List.getLastD]
  unfold lastPair
  rw [List.dropLast_concat,hlast,price_core hw]

lemma legal_core {L : List ℕ} {x : ℕ} (hr : Ready L) (hx : Legal L x) :
    IsFibbinary ((lastPair L).1 * (lastPair L).2 * core x) := by
  have ht := hx.2.2
  rw [core_spec (x*L.getLastD 0*L.dropLast.getLastD 0),fibbinary_pow_two_mul_iff,
    core_mul (Nat.mul_pos hx.1 hr.2) hr.1,core_mul hx.1 hr.2] at ht
  let a := (lastPair L).1
  let b := (lastPair L).2
  change IsFibbinary (core x * b * a) at ht
  change IsFibbinary (a * b * core x)
  rwa [show a*b*core x = core x*b*a by ring]

/-- At history L, can one legal step, using the least level of its
chosen core, make u compatible? Only the older core matters.
The second core and all inventory constraints are absorbed by the lift. -/
theorem door_iff {L : List ℕ} (hr : Ready L) (u : ℕ) :
    Door L u ↔ Joint (lastPair L).1 u := by
  have hb : Odd (lastPair L).2 := core_odd hr.2
  constructor
  · rintro ⟨K,⟨w,hw,hleg,rfl⟩,hg⟩
    have hf := legal_core hr hleg
    rw [price_core hw,mul_assoc] at hf
    unfold Clear at hg
    rw [price_view L hw] at hg
    change IsFibbinary ((lastPair L).2*w*u) at hg
    exact ⟨(lastPair L).2*w,Nat.mul_pos hb.pos hw.pos,hf,by rwa [mul_comm u]⟩
  · rintro ⟨z,hz,hx,hy⟩
    obtain ⟨c,hc,h1,h2⟩ := lift hb hz hx hy
    have hm : Move (lastPair L) ((lastPair L).2,c) := ⟨rfl,hc,h1⟩
    obtain ⟨K,hs,_,he⟩ := one_step hm hr rfl
    refine ⟨K,hs,?_⟩
    unfold Clear
    rw [he]
    change IsFibbinary ((lastPair L).2*c*u)
    rwa [show (lastPair L).2*c*u = u*(lastPair L).2*c by ring]

lemma actual_clear {m u : ℕ} (h : Clear (terms m) u) : admissible u m := by
  unfold admissible
  let a := (lastPair (terms m)).1
  let b := (lastPair (terms m)).2
  have hf : IsFibbinary (a*b*core u) := strip h
  exact restore _ _ hf

def OftenDoor (u : ℕ) := ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ Door (terms m) u

lemma before_returns {x u : ℕ} (hx : Odd x) (hr : Returns x) (hj : Joint x u) :
    OftenDoor u := by
  intro B
  obtain ⟨i,hi,⟨e,he⟩⟩ := hr (B+2)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  refine ⟨m,by omega,(door_iff (actual_ready m) u).mpr ?_⟩
  have hp : 0 < a (m+2) := a_pos (by omega)
  have hcore : core (a (m+2)) = x := by
    have h := oddPart_pow_two_mul e x
    rw [oddPart_of_odd hx,← he,core_spec (a (m+2)),oddPart_pow_two_mul,
      oddPart_of_odd (core_odd hp)] at h
    exact h
  unfold lastPair
  rw [terms_dropLast_getLastD]
  exact hcore.symm ▸ hj

/-- Failure of recurrence has a strict price consequence at every
sufficiently late opportunity, not just along a chosen subsequence. -/
theorem bypass {u : ℕ} (h : ¬ Late u) :
    ∃ B : ℕ, ∀ m : ℕ, B ≤ m → ∀ w : ℕ, Legal (terms m) w →
      Clear (terms m ++ [w]) u → a (m+4) < w := by
  unfold Late at h
  push Not at h
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun m hm w hw hc => ?_⟩
  refine lt_of_le_of_ne (least hw.1 hw.2.1 hw.2.2) ?_
  intro he
  apply hB (m+1) (by omega)
  have ht : terms (m+1) = terms m ++ [w] := by rw [terms,← at_stage,he]
  exact actual_clear (by rw [ht];exact hc)

end Odd266.Graph
