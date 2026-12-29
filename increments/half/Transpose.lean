import Contrast
import Parity
import Mathlib.Tactic.NormNum

/-! A certified way to resolve the very last integer of a bracket. The
input consists of two ordinary simple graphs and their three labels. -/
namespace OMA.S_half_connected_spanning_subgraphs.Triple
open SimpleGraph Join Parity
open scoped Classical
variable {k l n : ℕ} {f f' : Fin k ↪ Fin n} {g g' : Fin l ↪ Fin n}
variable {a b x : Fin k} {c d y : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

private lemma differ (hh : H.Connected) (ha : a ≠ x) (hb : b ≠ x) :
    (splitSet H a x).ncard % 2 ≠ (splitSet H b x).ncard % 2 ↔
      ∃ s, s a = false ∧ s b = true ∧ Opp H s := by
  have xor (c : Fin k → Bool) (hc : Opp H c) (i j) : c i ≠ c j ↔
      ∃ s, s i=false ∧ s j=true ∧ Opp H s := by
    constructor
    · intro hn
      cases hi : c i
      · exact ⟨c,hi,by cases hj : c j <;> simp_all,hc⟩
      · refine ⟨fun v => !(c v),by simp [hi],?_,?_⟩
        · cases hj : c j <;> simp_all
        · intro u v h
          simp only [Bool.not_eq_not]
          have hx := hc _ _ h
          cases hi : c u <;> cases hj : c v <;> simp_all
    · rintro ⟨d,h1,h2,hd⟩ he
      have iff := opp_reach hc hd (hh i j)
      rw [h1,h2,he] at iff
      cases hu : c j <;> simp_all
  by_cases h : ∃ c, Opp H c
  · obtain ⟨c,hc⟩ := h
    have ha' := (split_odd_of_connected ha hh).trans (xor c hc a x).symm
    have hb' := (split_odd_of_connected hb hh).trans (xor c hc b x).symm
    rw [← xor c hc a b]
    cases h1 : c a <;> cases h2 : c b <;> cases h3 : c x <;>
      simp [h1,h2,h3] at ha' hb' ⊢ <;> omega
  · have ha' : (splitSet H a x).ncard % 2 ≠ 1 := by
      intro hu;obtain ⟨c,_,_,hc⟩ := (split_odd_of_connected ha hh).mp hu
      exact h ⟨c,hc⟩
    have hb' : (splitSet H b x).ncard % 2 ≠ 1 := by
      intro hu;obtain ⟨c,_,_,hc⟩ := (split_odd_of_connected hb hh).mp hu
      exact h ⟨c,hc⟩
    exact iff_of_false (by omega) (fun ⟨c,_,_,hc⟩ => h ⟨c,hc⟩)

theorem delta_odd (ha : a ≠ x) (hb : b ≠ x) (hh : H.Connected) :
    Delta H a b x % 2 = 1 ↔ ∃ s, s a = false ∧ s b = true ∧ Opp H s := by
  rw [balance,← differ hh ha hb]
  omega

theorem one_step (F : Frame3 f g a b x c d y) (F' : Frame3 f' g' a b x d c y)
    (h : Disjoint (H.map f) (K.map g)) (h' : Disjoint (H.map f') (K.map g'))
    (hu : Delta H a b x * Delta K c d y = 1)
    (ht : 0 < H.edgeSet.ncard + K.edgeSet.ncard)
    (hlo : 2 * connectingCount (H.map f ⊔ K.map g) ≤ 2^(H.edgeSet.ncard + K.edgeSet.ncard))
    (hhi : 2^(H.edgeSet.ncard + K.edgeSet.ncard) ≤ 2 * connectingCount (H.map f' ⊔ K.map g')) :
    IsHalfConnected (H.map f ⊔ K.map g) ∨ IsHalfConnected (H.map f' ⊔ K.map g') := by
  have hp := product F F' h h'
  rw [hu] at hp
  have ht1 := joined_total h
  have ht2 := joined_total h'
  rw [← pow_add] at ht1 ht2
  unfold IsHalfConnected
  rw [ht1,ht2]
  have he : 2 ∣ 2^(H.edgeSet.ncard+K.edgeSet.ncard) := dvd_pow_self 2 ht.ne'
  omega
end OMA.S_half_connected_spanning_subgraphs.Triple

namespace OMA.S_half_connected_spanning_subgraphs.Triple
open SimpleGraph Join Parity
open scoped Classical
variable {k l n : ℕ} {f f' : Fin k ↪ Fin n} {g g' : Fin l ↪ Fin n}
variable {a b x : Fin k} {c d y : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

/-- The output obtained by swapping the first two labels on the right
has an exact one-state advantage when both local differences are +1. -/
theorem unit_bracket (F : Frame3 f g a b x c d y) (F' : Frame3 f' g' a b x d c y)
    (h : Disjoint (H.map f) (K.map g)) (h' : Disjoint (H.map f') (K.map g'))
    (hl : (splitSet H a x).ncard = (splitSet H b x).ncard + 1)
    (hr : (splitSet K c y).ncard = (splitSet K d y).ncard + 1)
    (ht : 0 < H.edgeSet.ncard + K.edgeSet.ncard) :
    (IsHalfConnected (H.map f ⊔ K.map g) ∨ IsHalfConnected (H.map f' ⊔ K.map g')) ↔
    2*connectingCount (H.map f ⊔ K.map g) ≤ 2^(H.edgeSet.ncard + K.edgeSet.ncard) ∧
    2^(H.edgeSet.ncard + K.edgeSet.ncard) ≤ 2*connectingCount (H.map f' ⊔ K.map g') := by
  have hu : Delta H a b x * Delta K c d y = 1 := by
    rw [balance,balance,hl,hr]
    push_cast
    ring
  refine ⟨?_,fun ⟨hlo,hhi⟩ => one_step F F' h h' hu ht hlo hhi⟩
  have hp := product F F' h h'
  rw [hu] at hp
  unfold IsHalfConnected
  rw [joined_total h,joined_total h',← pow_add]
  omega

theorem unit_bipartite (ha : a ≠ x) (hb : b ≠ x) (hh : H.Connected)
    (hl : (splitSet H a x).ncard = (splitSet H b x).ncard + 1) :
    ∃ s, s a = false ∧ s b = true ∧ Opp H s := by
  apply (delta_odd ha hb hh).mp
  rw [balance]
  omega

#print axioms delta_odd
#print axioms unit_bipartite
#print axioms unit_bracket
end OMA.S_half_connected_spanning_subgraphs.Triple
