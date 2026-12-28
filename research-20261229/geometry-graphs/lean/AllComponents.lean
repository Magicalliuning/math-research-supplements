import GraphLabels
import GlobalEnvelope
import EnvelopeFaces

/-! Sharp global polygonal envelope for the number of spanning
subgraphs with two connected components. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {G : Graph n}

lemma success_count (G : Graph n) : cnt G.edgeSet.toFinset ∅ success = (connectingCount G:ℝ) :=
  count_graph G (fun H => H.Connected)

lemma connected_count_pos (hc : G.Connected) : 0 < (connectingCount G:ℝ) := by
  unfold connectingCount
  exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨G,le_rfl,hc⟩)

theorem all_envelope (hc : G.Connected) (hw : EdgeWidth G r) (hr : 1 ≤ r) (s : Fin n) (u : ℝ) :
    ∃ k, ((allTwo G s).ncard:ℝ)+u*connectingCount G ≤
      (2:ℝ)^G.edgeSet.ncard*line (2^r-1) u k := by
  have hp : 0 < cnt G.edgeSet.toFinset ∅ success := by
    rw [success_count]
    exact connected_count_pos hc
  have h := global_envelope (cut_rules s) (graph_wide hw s) hr
    (graph_distinct _ s) hp u
  change ∃ k, (∑ S, cnt G.edgeSet.toFinset ∅ (labelled s S)) +
    u*cnt G.edgeSet.toFinset ∅ success ≤
    (2:ℝ)^G.edgeSet.toFinset.card*line (2^r-1) u k at h
  rw [total_two,success_count,← Set.ncard_eq_toFinset_card'] at h
  exact h

theorem all_facet (hc : G.Connected) (hw : EdgeWidth G r) (hr : 1 ≤ r) (s : Fin n) (j : ℕ) :
    let d : ℝ := 2^r-1
    ((allTwo G s).ncard:ℝ)+(1-j/d)*connectingCount G ≤
      (2:ℝ)^G.edgeSet.ncard*(d/(d+1))^j := by
  have hd : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  obtain ⟨k,hk⟩ := all_envelope hc hw hr s (1-j/(2^r-1))
  exact hk.trans (mul_le_mul_of_nonneg_left (max_line hd _ _) (by positivity))

theorem all_integer (hc : G.Connected) (hw : EdgeWidth G r) (hr : 1 ≤ r) (s : Fin n) (j : ℕ) :
    let d := 2^r-1
    let C := connectingCount G
    let B := (allTwo G s).ncard
    (d+1)^j*(d*B+d*C) ≤ (d+1)^j*(j*C) + d^(j+1)*2^G.edgeSet.ncard := by
  have hd : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hh := all_facet hc hw hr s j
  let d : ℝ := 2^r-1
  have h₁ : 0 < d := hd
  have h₂ : 0 < d+1 := by positivity
  have clear {B C N : ℝ} (h : B + (1-j/d)*C ≤ N*(d/(d+1))^j) :
      (d+1)^j*(d*B+d*C) ≤ (d+1)^j*(j*C)+d^(j+1)*N := by
    rw [div_pow] at h
    field_simp at h
    rw [pow_succ]
    linarith only [h]
  have ht := clear hh
  have heq : d = (↑((2:ℕ)^r-1):ℝ) := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [heq] at ht
  dsimp only
  exact_mod_cast ht

lemma half_conn (hh : IsHalfConnected G) : G.Connected := by
  have h : 0 < connectingCount G := by
    have hn : 0 < 2^G.edgeSet.ncard := by positivity
    unfold IsHalfConnected at hh
    omega
  unfold connectingCount at h
  obtain ⟨H,hH,hc⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
  exact hc.mono hH

theorem all_half_integer (hh : IsHalfConnected G) (hw : EdgeWidth G r) (hr : 1 ≤ r)
    (s : Fin n) (j : ℕ) :
    let d := 2^r-1
    let N := 2^G.edgeSet.ncard
    let B := (allTwo G s).ncard
    (d+1)^j*(2*d*B+d*N) ≤ ((d+1)^j*j + 2*d^(j+1))*N := by
  have ha := all_integer (half_conn hh) hw hr s j
  unfold IsHalfConnected at hh
  dsimp only at ha ⊢
  rw [← hh] at ha ⊢
  linarith only [ha]

#print axioms all_envelope
#print axioms all_integer
#print axioms all_half_integer
end OMA.S_half_connected_spanning_subgraphs.CutFlower
