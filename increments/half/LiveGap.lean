import JoinWindow

/-! An equal-degree independent set of *any* size in the original graph.
The estimate is independent of the total edge count and of whether
the neighborhoods coincide. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset FairStates Tune
open scoped Classical
variable {d k n m : ℕ} {G : SimpleGraph (Fin n)} {u : Fin k ↪ Fin n}

theorem uniform_gap (hd : 26≤d) (ha : 1/2≤keep d ^k) :
    1 < 4*(keep d^k-1/2)*(2*2^d:ℝ)^(2*depth d+2) := by
  have hu := over_half ha
  by_cases hs : 2^d≤4*k
  · obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^d≠0 by positivity)
    have hp' : p+1=2^d := hp.symm
    have hm := depth_lt hd hs
    have h4 : 4*2<2^depth d := lt_of_lt_of_le (by decide : 4*2<2^4)
      (Nat.pow_le_pow_right (by decide : 0<2) (depth_ge d))
    have hc := choose_ratio (by positivity : 0<(2:ℕ)^d) hu (hm.le.trans hu) h4
      (depth_sq d) ⟨d/2+3,rfl⟩
    have hh := half_gap hp' hm (L:=2*2^d)
      (by have := Nat.two_pow_pos d;omega) (by omega) (depth_even d)
      (by simpa using hc)
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← as_ratio hp'] at hh
    exact hh ha
  have hw : 1/2 < keep d ^ k - (1/4:ℝ) := lt_of_not_ge (fun h => hs (force_scale h))
  have hk : 1<4*(keep d^k-1/2) := by linarith
  exact hk.trans_le (le_mul_of_one_le_right (by linarith)
    (one_le_pow₀ (by have hh : (1:ℝ)≤2^d := one_le_pow₀ (by norm_num);linarith)))

def stranded (G : SimpleGraph (Fin n)) (u : Fin k ↪ Fin n) (F : SimpleGraph (Fin n)) :=
  (∀ i, Live G (u i) F) ∧ ¬F.Connected

theorem live_gap (hg : IsHalfConnected G) (hd : 26≤d) (he : ∀ i j, ¬ G.Adj (u i) (u j))
    (hu : ∀ i, G.degree (u i)=d) :
    1 < 4*pr G (stranded G u)*(2*2^d:ℝ)^(2*depth d+2) := by
  let L := fun F => ∀ i, Live G (u i) F
  have hl : pr G L = keep d ^ k := by
    unfold L
    rw [independent_row u u.injective he]
    simp only [hu,prod_const,card_univ,Fintype.card_fin]
    rfl
  have hv : rel G ≤ pr G L := by
    apply pr_mono
    intro F hf hc i
    have hx : 0<G.degree (u i) := by rw [hu];omega
    rw [← card_neighborFinset_eq_degree] at hx
    obtain ⟨x,hx⟩ := card_pos.mp hx
    exact live_of_connected hf hc ((mem_neighborFinset _ _ _).mp hx).ne
  have hk : pr G L ≤ rel G + pr G (stranded G u) := by
    refine le_trans ?_ (FairStates.union G SimpleGraph.Connected (stranded G u))
    exact pr_mono (fun _ _ h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩)
  rw [(half _).mp hg,hl] at hv hk
  exact (uniform_gap hd hv).trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by positivity))

theorem live_gap_integer (hg : IsHalfConnected G) (hd : 26≤d)
    (he : ∀ i j, ¬ G.Adj (u i) (u j)) (hu : ∀ i, G.degree (u i)=d) :
    2^G.edgeSet.ncard < 4*Join.ways G (stranded G u)*(2*2^d)^(2*depth d+2) := by
  have hh := live_gap hg hd he hu
  rw [pr,← mul_div_assoc,div_mul_eq_mul_div,one_lt_div (by positivity)] at hh
  exact_mod_cast hh

#print axioms live_gap_integer
#print axioms uniform_gap
#print axioms live_gap
end OMA.S_half_connected_spanning_subgraphs.PowerTable
