import MixtureSize
import ProjectStates
import Mathlib.Tactic.IntervalCases

/-! When the outside has fewer vertices than the base, no internal
restriction on the outside is needed if the core is sufficiently reliable. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Stars Joins Bundle PowerTable FairStates Tune
open scoped Classical
variable {r t : ℕ} {G : SimpleGraph (Fin (r+t))} {H : SimpleGraph (Fin r)}

lemma joined_original (H : SimpleGraph (Fin r)) (t : ℕ) :
    (full H t).comap (old r t)=H := by
  ext x y
  rw [comap_adj]
  exact joinInd_adj_old_old H x y

lemma original_error (H : SimpleGraph (Fin r)) (t : ℕ) (a : Fin r) :
    pr (full H t) (fun F => ¬Together (old r t) a F) ≤ 1-rel H := by
  rw [FairStates.compl]
  apply sub_le_sub_left
  have he := Dom.projection (full H t) (old r t)
  rw [joined_original] at he
  rw [← he]
  apply pr_mono
  intro F _ hc i
  exact (hc a i).map (show F.comap (old r t) →g F from
    ⟨old r t,fun h => h⟩)

lemma pow_cost (hr : 4≤r) : (r:ℝ)*step r ≤ 1/4 := by
  induction r,hr using Nat.le_induction with
  | base => norm_num [step]
  | succ r hr ih =>
    rw [Nat.cast_add_one,step_succ]
    have ht : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
    nlinarith only [ih,mul_le_mul_of_nonneg_right ht (step_pos r).le]

theorem high_small (hr : 4≤r) (ht : t<r) (hp : 3/4 ≤ rel H) : 1/2 < rel (full H t) := by
  let a : Fin r := ⟨0,by omega⟩
  have he := probability a H (fun _ : Fin t => (univ : Finset (Fin r)))
  simp only [card_univ,Fintype.card_fin,prod_const] at he
  have h1 : keep r^t-(1-rel H)≤rel (full H t) :=
    (sub_le_sub_left (original_error H t a) _).trans he.1
  have h2 : (t:ℝ)*step r < 1/4 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by exact_mod_cast ht) (step_pos r)) (pow_cost hr)
  have h3 : 1-t*step r≤keep r^t := lower_pow _ (step_pos _).le (step_le _) _
  linarith

theorem high_super (hr : 4≤r) (ht : t<r) (hp : 3/4 ≤ rel H) (hg : full H t≤G) :
    ¬ IsHalfConnected G := super_half (high_small hr ht hp) hg

lemma clique_ge (hr : 7≤r) : 3/4 ≤ rel (⊤ : SimpleGraph (Fin r)) := by
  change 3/4 ≤ (connectingCount (⊤ : SimpleGraph (Fin r)):ℝ)/2^(⊤ : SimpleGraph (Fin r)).edgeSet.ncard
  rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (4:ℝ),top_edge_card]
  exact_mod_cast SplitClique.clique_conn_three_fourths hr

lemma tiny_cliques (hr : 4≤r) (hu : r<7) (ht : t<r) :
    (1/2:ℝ) < rel (full (⊤ : SimpleGraph (Fin r)) t) := by
  let K := joinInd (⊤ : SimpleGraph (Fin r)) t
  have hh : (2:ℤ)^K.edgeSet.ncard < 2*(connectingCount K:ℤ) := by
    unfold K
    rw [joinInd_edge_card,top_edge_card]
    have e : r=4 ∨ r=5 ∨ r=6 := by omega
    rcases e with rfl|rfl|rfl
    · rw [SplitClique.k4_count]
      interval_cases t <;> norm_num
    · rw [SplitMod24.k5_count]
      interval_cases t <;> norm_num
    · rw [SplitMod24.k6_count]
      interval_cases t <;> norm_num
  change (1/2:ℝ)<connectingCount K/2^K.edgeSet.ncard
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm _ (2:ℝ)]
  exact_mod_cast (show 2^K.edgeSet.ncard < 2*connectingCount K by exact_mod_cast hh)

lemma complete_small (hr : 4≤r) (ht : t<r) :
    (1/2:ℝ)<rel (full (⊤ : SimpleGraph (Fin r)) t) := by
  by_cases ha : 7≤r
  · exact high_small hr ht (clique_ge ha)
  exact tiny_cliques hr (by omega) ht

theorem contains_clique (hd : denseSide (r:=r) (t:=t) G)
    (hc : ∀ i j,i≠j → G.Adj (old r t i) (old r t j)) :
    full (⊤ : SimpleGraph (Fin r)) t ≤ G := by
  intro x y e
  rcases e with e|e
  · obtain ⟨i,j,he,rfl,rfl⟩ := (map_adj _ _ _ _).mp e
    exact hc i j he.ne
  exact contains_all hd (Or.inr e)

theorem clique_mixture {k : ℕ} (hr : 4≤r) {x y : Fin k → Fin (r+t)}
    (h : Rows G (old r t) x y) (hd : denseSide (r:=r) (t:=t) G)
    (hc : ∀ i j,i≠j → G.Adj (old r t i) (old r t j)) :
    ¬IsHalfConnected G := by
  rcases le_or_gt r t with ht|ht
  · exact outside_majority hr ht h hd
  exact super_half (complete_small hr ht) (contains_clique hd hc)

#print axioms high_small
#print axioms high_super
#print axioms complete_small
#print axioms clique_mixture
end OMA.S_half_connected_spanning_subgraphs.Clone
