import OutsideCut
import TinyJoins
import CutBands

/-! The large independent/matching side may be counted by vertices
instead of blocks. For a short side use the complete bipartite subgraph.
For a long side bound the chance that a cut of the old core is missed. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset PowerTable FairStates Tune Stars Monotonicity
open scoped Classical
variable {n r k t D lo hi : ℕ}
variable {G : SimpleGraph (Fin (r+t))} {x y : Fin k → Fin (r+t)}

def denseSide (G : SimpleGraph (Fin (r+t))) :=
  ∀ i j, G.Adj (old r t i) (tip r t j)

lemma contains_all (hg : denseSide (r:=r) (t:=t) G) : full (⊥ : SimpleGraph (Fin r)) t ≤ G := by
  intro a b e
  rcases e with e|e
  · obtain ⟨_,_,he,_,_⟩ := (map_adj _ _ _ _).mp e
    exact he.elim
  obtain ⟨z,_,he|he⟩ := Bundle.at_link e
  · rw [he.1,he.2];exact hg _ _
  rw [he.1,he.2];exact (hg _ _).symm

lemma super_half {K F : SimpleGraph (Fin n)} (h : (1/2:ℝ) < rel K) (hF : K≤F) :
    ¬IsHalfConnected F := by
  change (1/2:ℝ)<connectingCount K/2^K.edgeSet.ncard at h
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm _ (2:ℝ)] at h
  have ht : 2^K.edgeSet.ncard < 2*connectingCount K := by exact_mod_cast h
  obtain ⟨T,hl,hT⟩ := Set.nonempty_of_ncard_ne_zero (show connectingCount K≠0 by intro eq; rw [eq,mul_zero] at ht;exact Nat.not_lt_zero _ ht)
  exact (supergraph_gt_half_not_half (hT.mono hl) ht hF).2

lemma short_reject (hg : denseSide (r:=r) (t:=t) G) (hr : 0<r)
    (hD : 0<D) (h : cutBand D r lo hi) (hl : lo≤t) (hu : t≤hi) : ¬IsHalfConnected G :=
  super_half ((cut_band hD h hl hu).trans_le (cut_lower _ _ ⟨0,hr⟩)) (contains_all hg)

lemma corner {G : SimpleGraph (Fin (4+4))} (hg : denseSide (r:=4) (t:=4) G) :
    ¬ IsHalfConnected G := by
  let K := full (⊥ : SimpleGraph (Fin 4)) 4
  have h := table_value (0:Fin 4) (⊥ : SimpleGraph (Fin 4)) 4 ∅ (by simp)
  rw [four_table,show (4:ℕ).factorial=24 by decide] at h
  have hc : connectingCount K=36317 := by
    change connectingCount (full (⊥ : SimpleGraph (Fin 4)) 4)=36317
    omega
  have ht : 2^K.edgeSet.ncard < 2*connectingCount K := by
    rw [hc,show 2^K.edgeSet.ncard=65536 by unfold K;rw [join_edges,edgeSet_bot,Set.ncard_empty];decide]
    decide
  obtain ⟨T,hl,hT⟩ := Set.nonempty_of_ncard_ne_zero (by omega : connectingCount K≠0)
  exact (supergraph_gt_half_not_half (hT.mono hl) ht (contains_all hg)).2

def farBand (D r u : ℕ) : Prop :=
  D+2*2^(r-1)*(bounds D 9 16 30 (u+1)).2 < 2*(bounds D (2^r-1) (2^r) 30 u).1

instance (D r u : ℕ) : Decidable (farBand D r u) := by unfold farBand;infer_instance

lemma long_estimate (hD : 0<D) (h : farBand D r hi) (hk : k≤hi) (ht : hi<t) :
    (1/2:ℝ) < keep r^k-2^(r-1)*(9/16:ℝ)^t := by
  unfold farBand at h
  have hx := (Nat.cast_lt (α:=ℝ)).mpr h
  push_cast at hx
  have h1 := (keep_box hD r hi).1.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (keep_ge r) (keep_le r) hk)
      (Nat.cast_nonneg D))
  have h2 : (D:ℝ)*(9/16)^t ≤ (bounds D 9 16 30 (hi+1)).2 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt ht))
        (Nat.cast_nonneg D)) ?_
    simpa only [Nat.cast_ofNat] using
      (bounds_sound hD (by decide : 0<16) (by decide : 9≤16) 30 (hi+1)).2
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg D)
  linarith only [hx,h1,mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤2^(r-1))]

lemma large_reject (h : Rows G (old r t) x y) (hd : denseSide (r:=r) (t:=t) G)
    (hr : 11≤r) (ht : r≤t) : ¬IsHalfConnected G := by
  by_cases hk : r≤k
  · exact mixed_exclusion hr hk h
  intro hz
  have he := (mixed_estimate h ⟨0,by omega⟩ (tip r t) hd).1
  rw [(half _).mp hz] at he
  apply no_mixed_window hr (le_refl r)
  have hu : keep r^r≤keep r^k := pow_le_pow_of_le_one (keep_ge _) (keep_le _) (by omega)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4)
    (by norm_num) ht) (Nat.cast_nonneg r)
  refine ⟨(sub_le_sub hu hm).trans he,?_⟩
  have ha (m : ℕ) (hm : 1≤m) : 2*m≤2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ];omega
  have hb : (r:ℝ)*step r≤1/2 := by
    rw [step,one_div_pow,← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,mul_comm]
    exact_mod_cast ha r (by omega)
  exact le_trans (by linarith : 1/2 ≤ 1-r*step r)
    (lower_pow _ (step_pos r).le (step_le r) r)

theorem bands (h : Rows G (old r t) x y) (hd : denseSide (r:=r) (t:=t) G)
    (hr : 4≤r) (hl : lo≤t) (hD : 0<D) (u v z : ℕ)
    (h1 : cutBand D r lo u) (h2 : cutBand D r (u+1) v) (h3 : cutBand D r (v+1) z)
    (h4 : overBand D r (z+1)) (h5 : farBand D r z) : ¬IsHalfConnected G := by
  by_cases h0 : t≤u
  · exact short_reject hd (by omega) hD h1 hl h0
  by_cases hu : t≤v
  · exact short_reject hd (by omega) hD h2 (by omega) hu
  by_cases hv : t≤z
  · exact short_reject hd (by omega) hD h3 (by omega) hv
  intro hg
  have ha := (mixed_window h ⟨0,by omega⟩).2
  have hb := mixed_cut hr h hd
  rw [(half _).mp hg] at ha hb
  have hk : k≤z := by
    by_contra! hh
    exact ha.not_gt (above_band hD h4 (by omega))
  exact hb.not_gt (long_estimate hD h5 hk (by omega))

#print axioms long_estimate
#print axioms large_reject
#print axioms bands
end OMA.S_half_connected_spanning_subgraphs.Clone
