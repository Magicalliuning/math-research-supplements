import PowerBarrier
import StarProbability

/-! A common-neighbor estimate valid for every base graph. The exact
binomial power is the probability that no member of the independent
side is isolated, even when the core has no internal edges at all. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Stars FairStates Finset Tune
open scoped Classical
variable {r k n : ℕ} {F : SimpleGraph (Fin n)}

lemma via_common (u : Fin r ↪ Fin n) (v : Fin k ↪ Fin n)
    (he : ∀ i j, F.Adj (u i) (v j)) (a : Fin r) :
    pr F (fun H => ¬Together u a H) ≤ (r:ℝ)*(3/4)^k := by
  have h (i : Fin r) : pr F (fun H => ¬H.Reachable (u a) (u i)) ≤ (3/4:ℝ)^k := by
    by_cases hai : a=i
    · subst i
      have hz : pr F (fun H => ¬H.Reachable (u a) (u a))=0 := by simp
      rw [hz];positivity
    have hh := no_two_step univ v (u.injective.ne hai) v.injective
      (fun j _ => ⟨he a j,he i j⟩)
    rw [card_univ,Fintype.card_fin] at hh
    rw [← hh]
    exact pr_mono (fun _ _ hn _ _ e => hn (e.1.reachable.trans e.2.symm.reachable))
  have hm := union_bound F univ (fun i H => ¬H.Reachable (u a) (u i))
  have h0 : (fun H => ¬Together u a H) =
      fun H : SimpleGraph (Fin n) => ∃ i ∈ univ, ¬H.Reachable (u a) (u i) := by
    funext H;simp [Together]
  rw [h0]
  refine hm.trans ?_
  have hs := sum_le_sum (s:=univ) (fun i _ => h i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hs

abbrev full (G : SimpleGraph (Fin r)) (k : ℕ) :=
  Stars.attach G (fun _ : Fin k => (univ : Finset (Fin r)))

lemma through_tips (G : SimpleGraph (Fin r)) (a : Fin r) (k : ℕ) :
    pr (full G k) (fun H => ¬Together (old r k) a H) ≤ (r:ℝ)*(3/4)^k := by
  apply via_common (old r k) (tip r k)
  intro i j
  exact ((adj_tip _ _ _ _).mpr ⟨i,mem_univ _,rfl⟩).symm

theorem window (G : SimpleGraph (Fin r)) (a : Fin r) (k : ℕ) :
    keep r^k - (r:ℝ)*(3/4)^k ≤ rel (full G k) ∧ rel (full G k) ≤ keep r^k := by
  have hh := probability a G (fun _ : Fin k => (univ : Finset (Fin r)))
  simp only [card_univ,Fintype.card_fin,prod_const] at hh
  exact ⟨(sub_le_sub_left (through_tips G a k) _).trans hh.1,hh.2⟩

lemma small_error (hr : 16≤r) : (r:ℝ)*(3/4)^r ≤ 1/4 := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [Nat.cast_add_one,pow_succ]
    have hh : (3:ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
    linarith only [ih,mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ (3/4)^r)]

lemma force_scale (h : keep r ^ k - (1/4:ℝ) ≤ 1/2) : 2^r≤4*k := by
  have ht := lower_pow (step r) (step_pos _).le (step_le _) k
  unfold keep at h
  have hs : 1≤4*(k:ℝ)*step r := by linarith
  rw [step,one_div_pow,← div_eq_mul_one_div,one_le_div (by positivity)] at hs
  exact_mod_cast hs

theorem no_join_above (hr : 26≤r) (G : SimpleGraph (Fin r))
    (hh : IsHalfConnected (full G k)) : (1/4:ℝ)<r*(3/4)^k := by
  obtain ⟨hl,hu⟩ := window G ⟨0,by omega⟩ k
  rw [(half _).mp hh] at hl hu
  by_contra! h
  have hk := force_scale (r:=r) (k:=k) (by linarith)
  exact no_half_window hr hk hu (by linarith)

theorem no_large_join (hr : 26≤r) (hk : r≤k) (G : SimpleGraph (Fin r)) :
    ¬ IsHalfConnected (full G k) := by
  intro h
  have hh := no_join_above hr G h
  exact hh.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ)≤3/4) (by norm_num) hk) (Nat.cast_nonneg r)).trans
    (small_error (by omega)))

lemma small_clique_error (hr : 26≤r) : (r:ℝ)*(3/4)^(r-2) ≤ 1/4 := by
    induction r,hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      rw [Nat.cast_add_one,show r+1-2=r-2+1 by omega,pow_succ]
      have hh : (3:ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
      linarith only [ih,mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ (3/4)^(r-2))]

theorem no_large_split (hr : 26≤r) (k : ℕ) :
    ¬ IsHalfConnected (full (⊤ : SimpleGraph (Fin r)) k) := by
  intro h
  let a : Fin r := ⟨0,by omega⟩
  have he (i j : Fin r) (hn : i≠j) :
      (full (⊤ : SimpleGraph (Fin r)) k).Adj (old r k i) (old r k j) :=
    Or.inl (map_adj_apply.mpr (show (⊤ : SimpleGraph (Fin r)).Adj i j from hn))
  have hc := clique_bad (old r k) (old r k).injective he a
  have ht := probability a (⊤ : SimpleGraph (Fin r)) (fun _ : Fin k =>
    (univ : Finset (Fin r)))
  simp only [card_univ,Fintype.card_fin,prod_const] at ht
  have hs := small_clique_error hr
  have hd : keep r^k-1/4≤1/2 := by
    refine le_trans (sub_le_sub_left (hc.trans hs) _) ?_
    exact ht.1.trans_eq ((half _).mp h)
  have hk := force_scale hd
  obtain ⟨hl,hu⟩ := window (⊤ : SimpleGraph (Fin r)) a k
  rw [(half _).mp h] at hl hu
  exact no_half_window hr hk hu (by linarith)

#print axioms window
#print axioms no_join_above
#print axioms no_large_join
#print axioms no_large_split
end OMA.S_half_connected_spanning_subgraphs.PowerTable
