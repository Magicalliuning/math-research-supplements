import EnvelopeStep

/-! Sharp two-terminal envelope at every integer minimum cut r ≥ 1
and every real parameter. A connected completion is counted directly
in the original simple graph. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {W R : Edges n} {s t : Fin n} {u : ℝ}

lemma when_linked (h : (g W).Reachable s t) (hst : s ≠ t)
    (hr : 0 < r) (R : Edges n) (u : ℝ) : Dominated W R s t r u := by
  by_cases hu : 0 ≤ u
  · refine ⟨0,?_,?_⟩
    · rw [no_split h,zero_add,line]
      simp only [Nat.cast_zero,zero_div,add_zero,pow_zero,mul_one]
      rw [mul_comm _ u]
      exact mul_le_mul_of_nonneg_left (cnt_le _ _ _) hu
    exact fun h' => (hst (empty_reach (h' ▸ h))).elim
  obtain ⟨k,hk⟩ := positive_line (sub_pos.mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hr.ne')) u
  apply strict_dom
  refine ⟨k,?_⟩
  rw [no_split h,zero_add]
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hu).le (cnt_nonneg _ _ _))
    (mul_pos (by positivity) hk)

theorem all_width (hst : s ≠ t) (hr : 0 < r)
    (hw : width W R s t r) (hd : Disjoint W R) (u : ℝ) : Dominated W R s t r u := by
  induction R using Finset.strongInductionOn generalizing W u with
  | _ R ih =>
    by_cases hst' : (g W).Reachable s t
    · exact when_linked hst' hst hr R u
    by_cases hc : joins (W ∪ R)
    case neg =>
      obtain ⟨h₁,h₂⟩ := no_counts hw hr hc
      obtain ⟨k,hk⟩ := positive_line
        (sub_pos.mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hr.ne')) u
      apply strict_dom
      refine ⟨k,?_⟩
      rw [h₁,h₂,mul_zero,add_zero]
      exact mul_pos (by positivity) hk
    by_cases he : essential W R s t r
    case neg =>
      obtain ⟨e,hm,hw'⟩ := can_erase hw he
      have hc' := contract_width hw {e}
      have hd' := contract_disjoint hd {e}
      rw [union_singleton,sdiff_singleton_eq_erase] at hc' hd'
      exact combine hm (ih _ (erase_ssubset hm) hw' (hd.mono_right (erase_subset _ _)) u)
        (ih _ (erase_ssubset hm) hc' hd' u)
    have hf := first_tight hw he hr hst'
    have hp := card_pos.mp (hr.trans_le hf.2.ge)
    rcases fork_or_bundle hp with ⟨i,v,j,w,ha⟩|⟨v,hb⟩
    · have hr' := (fork_width ha).trans hf.2.le
      exact strict_dom (branch_envelope hc hw he hd hr' hst' ha u)
    · exact prepend hf hr hb (ih _ (sdiff_ssubset inter_subset_left hp)
        (contract_width hw _) (contract_disjoint hd _) _)

lemma residual_split (G : Graph n) (s t : Fin n) :
    cnt G.edgeSet.toFinset ∅ (sep s t) = ((splitSet G s t).ncard:ℝ) := by
  have h := count_graph G (fun H => touches H s t ∧ ¬H.Reachable s t)
  unfold sep
  rw [h]
  have he : {H | H ≤ G ∧ touches H s t ∧ ¬H.Reachable s t} = splitSet G s t := by
    ext H
    change H ≤ G ∧ touches H s t ∧ ¬H.Reachable s t ↔
      (H ≤ G ∧ touches H s t) ∧ ¬H.Reachable s t
    rw [and_assoc]
  rw [he]

theorem simple_envelope {G : Graph n} (hst : s ≠ t) (hr : 0 < r)
    (h : CutAtLeast G s t r) (u : ℝ) :
    ∃ k, ((splitSet G s t).ncard:ℝ) + u * connectingCount G ≤
        (2:ℝ)^G.edgeSet.ncard * line (2^r-1) u k ∧
      (2 ≤ r → ((splitSet G s t).ncard:ℝ) + u * connectingCount G <
        (2:ℝ)^G.edgeSet.ncard * line (2^r-1) u k) := by
  have hw : width ∅ G.edgeSet.toFinset s t r := by
    intro S hs
    rw [cut,cut_card]
    exact h S hs.src hs.dst
  obtain ⟨k,hk,hsk⟩ := all_width hst hr hw (by simp) u
  have hc : cnt G.edgeSet.toFinset ∅ joins = (connectingCount G:ℝ) :=
    count_graph G (fun H => H.Connected)
  rw [residual_split,hc,← Set.ncard_eq_toFinset_card'] at hk hsk
  exact ⟨k,hk,hsk rfl⟩

#print axioms all_width
#print axioms simple_envelope
end OMA.S_half_connected_spanning_subgraphs.CutFlower
