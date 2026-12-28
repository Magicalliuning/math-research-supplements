import GraphEntropy

/-! Splitting the two-component states into terminal-separating states
and those in which the two terminals are together. -/
noncomputable section
open SimpleGraph Finset BitEntropy Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {G H : Graph n} {s t : Fin n}

lemma cut_positive (hc : G.Connected) (h : two s H) :
    1 ≤ (crossing G (side s H)).edgeSet.ncard := by
  obtain ⟨hn,v,hv⟩ := h
  by_contra! hn'
  have hz : (crossing G (side s H)).edgeSet.ncard = 0 := by omega
  have he : (crossing G (side s H)).edgeSet = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp hz
  have hs : ∀ i j, G.Adj i j → (H.Reachable s i ↔ H.Reachable s j) := by
    intro i j had
    by_contra hne
    have hm : s(i,j) ∈ (crossing G (side s H)).edgeSet :=
      by rw [mem_edgeSet]; exact ⟨had,hne⟩
    rw [he] at hm
    contradiction
  exact hn (finish_touch hv ((propagate hc _ hs s v).mp (Reachable.refl _)))

lemma two_split (h : two s H) (hr : ¬H.Reachable s t) :
    touches H s t := by
  obtain ⟨_,v,hv⟩ := h
  have ht := (hv t).resolve_left hr
  exact fun i => (hv i).imp id ht.symm.trans

lemma theta_nonneg (j : ℕ) : 0 ≤ theta j := by
  have h := increasing (Nat.zero_le j)
  simpa [theta] using h

lemma ncard_as_sum {α : Type*} [Fintype α] (X : Set α) :
    (X.ncard:ℝ) = ∑ a, if a ∈ X then (1:ℝ) else 0 := by
  rw [sum_boole,← Set.ncard_coe_finset]
  exact congrArg (fun S : Set α => (S.ncard:ℝ)) (by ext; simp)

lemma input_cost (hc : G.Connected) (hr : CutAtLeast G s t r) (H : Graph n) :
    theta r * (if H ∈ splitSet G s t then 1 else 0) +
    log 2 * (if H ∈ extra G s t then 1 else 0) ≤
      ∑ S, theta (crossing G S).edgeSet.ncard *
        (if H ∈ doubles G s S then 1 else 0) := by
  have haux := single_le_sum (f := fun S => theta (crossing G S).edgeSet.ncard *
      (if H ∈ doubles G s S then 1 else 0))
    (fun S _ => mul_nonneg (theta_nonneg _) (by split <;> norm_num))
    (mem_univ (side s H))
  apply le_trans _ haux
  by_cases hs : H ∈ splitSet G s t
  · obtain ⟨⟨hle,ht⟩,hn⟩ := (show (H ≤ G ∧ touches H s t) ∧ ¬H.Reachable s t from hs)
    have he : H ∉ extra G s t := fun h => hn h.2.2
    have hd : H ∈ doubles G s (side s H) := ⟨hle,⟨fun h => hn (h s t),t,ht⟩,rfl⟩
    rw [if_pos hs,if_neg he,if_pos hd,mul_one,mul_one,mul_zero,add_zero]
    exact increasing (hr _ (Reachable.refl _) hn)
  rw [if_neg hs,mul_zero,zero_add]
  by_cases he : H ∈ extra G s t
  · have hd : H ∈ doubles G s (side s H) := ⟨he.1,he.2.1,rfl⟩
    rw [if_pos he,if_pos hd,mul_one,mul_one]
    have h := increasing (cut_positive hc he.2.1)
    rwa [show theta 1 = log 2 by norm_num [theta]] at h
  rw [if_neg he,mul_zero]
  exact mul_nonneg (theta_nonneg _) (by split <;> norm_num)

theorem terminal_entropy (hc : G.Connected) (hr : CutAtLeast G s t r) :
    theta r * ((splitSet G s t).ncard:ℝ) + log 2 * ((extra G s t).ncard:ℝ) ≤
      potential G.edgeSet.ncard (connectingCount G) := by
  let _ : Fintype (Graph n) := Fintype.ofFinite _
  apply le_trans _ (graph_entropy G s)
  simp_rw [ncard_as_sum, mul_sum]
  rw [← sum_add_distrib, sum_comm (s := univ (α := Set (Fin n)))]
  exact sum_le_sum fun H _ => input_cost hc hr H

theorem half_entropy (hh : IsHalfConnected G) (hr : CutAtLeast G s t r) :
    theta r * ((splitSet G s t).ncard:ℝ) + log 2 * ((extra G s t).ncard:ℝ) ≤
      (connectingCount G:ℝ) * log 2 := by
  have he : 2 * (connectingCount G:ℝ) = 2^G.edgeSet.ncard := by
    unfold IsHalfConnected at hh
    exact_mod_cast hh
  have hpos : 0 < (connectingCount G:ℝ) := by
    have h : 0 < (2:ℝ)^G.edgeSet.ncard := by positivity
    linarith
  have hc : G.Connected := by
    have hn : connectingCount G ≠ 0 := by exact_mod_cast hpos.ne'
    obtain ⟨H,hle,hH⟩ := Set.nonempty_of_ncard_ne_zero hn
    exact hH.mono hle
  have hl := congrArg Real.log he
  rw [log_mul (by norm_num) hpos.ne',log_pow] at hl
  have h := terminal_entropy hc hr
  rwa [potential,← hl,add_sub_cancel_right] at h

#print axioms terminal_entropy
#print axioms half_entropy
end OMA.S_half_connected_spanning_subgraphs.CutFlower
