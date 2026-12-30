import LogLoss

/-! The last small maximum degrees need an integer grid. For maximum
degree three the root correction is essential. -/
namespace OMA.S_half_connected_spanning_subgraphs.Isolation
open SimpleGraph Finset Tune Frontier BlockFrontier Real
open scoped Classical
variable {n d e : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}

lemma exact_step (he : e≤d) : ((2^(d-e):ℕ):ℝ)*step d=step e := by
  rw [step,step,one_div_pow,one_div_pow,Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_one_div,
    div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel he,one_mul]

noncomputable def units (G : SimpleGraph (Fin n)) (r : Fin n) : ℕ :=
  ∑ i∈rest r, 2^(G.degree r-G.degree i)

lemma scaled (hm : ∀ i, G.degree i ≤ G.degree r) :
    (2:ℝ)^G.degree r * mass G=units G r+1 := by
  have h := grid (fun i => G.degree i) (rest r) (G.degree r) (fun i _ => hm i)
  have he : mass G=(∑ i∈rest r,step (G.degree i))+step (G.degree r) :=
    (sum_erase_add univ (fun i => step (G.degree i)) (mem_univ r)).symm
  rw [he,mul_add,h,step,one_div_pow,← div_eq_mul_one_div,div_self (by positivity)]
  rfl

lemma clustered (hm : ∀ i, G.degree i ≤ G.degree r) :
    load G (rest r) ≤ keep (G.degree r)^units G r := by
  unfold units
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => keep_ge _)
  intro i _
  have hh := lower_pow _ (step_pos (G.degree r)).le (step_le _)
    (2^(G.degree r-G.degree i))
  rw [exact_step (hm i)] at hh
  exact hh

lemma three_needed (hn : 4≤n) (hg : High G) (hm : ∀ i, G.degree i ≤ G.degree r) :
    3≤G.degree r := by
  by_contra! h
  have hh (i : Fin n) : 1/4 ≤ step (G.degree i) :=
    (show (1/4:ℝ)≤step 2 by norm_num [step]).trans (step_mono ((hm i).trans (by omega)))
  have he := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at he
  have ht : (4:ℝ)≤n := by exact_mod_cast hn
  have hs : (n:ℝ)*(1/4)≤3/4 := he.trans (high_mass (by omega) hg)
  linarith

lemma small_max (hn : 4≤n) (hg : High G) (hm : ∀ i, G.degree i ≤ G.degree r)
    (hd : G.degree r≤4) : mass G < log 2 := by
  have h3 := three_needed hn hg hm
  have he := scaled hm
  have hu := clustered hm
  by_contra! hs
  have hμ : 11/16 < mass G := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hs
  have h : G.degree r=3 ∨ G.degree r=4 := by omega
  rcases h with hd3|hd4
  · have h0 := plain_factor (by omega) hg r
    rw [hd3] at he hu h0
    have hc : 5≤units G r := by
      by_contra! h'
      have h'' : (units G r:ℝ) ≤ 4 := by exact_mod_cast (show units G r≤4 by omega)
      linarith
    have h1 := hu.trans (pow_le_pow_of_le_one (keep_ge 3) (keep_le 3) hc)
    have h2 := h0.trans (mul_le_mul_of_nonneg_right h1 (by norm_num [step]))
    norm_num [keep,step] at h2
  rw [hd4] at he hu
  have hc : 11≤units G r := by
    by_contra! h'
    have h'' : (units G r:ℝ) ≤ 10 := by exact_mod_cast (show units G r≤10 by omega)
    linarith
  have h1 := hu.trans (pow_le_pow_of_le_one (keep_ge 4) (keep_le 4) hc)
  have h2 := (base_product (by omega) hg r).trans h1
  norm_num [keep,step] at h2

theorem log_limit (hn : 4≤n) (hg : 2^G.edgeSet.ncard ≤ 2*connectingCount G) :
    ∑ i, (1/2:ℝ)^G.degree i < Real.log 2 := by
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun i => G.degree i) ⟨⟨0,by omega⟩,mem_univ _⟩
  have hm : ∀ i, G.degree i ≤ G.degree r := fun i => hr i (mem_univ _)
  rcases le_or_gt (G.degree r) 4 with h|h
  · exact small_max hn hg hm h
  exact large_max (by omega) hg hm h

theorem half_log (hn : 4≤n) (hg : IsHalfConnected G) :
    ∑ i, (1/2:ℝ)^G.degree i < Real.log 2 :=
  log_limit hn (show 2^G.edgeSet.ncard ≤ 2*connectingCount G from Eq.ge hg)

#print axioms clustered
#print axioms small_max
#print axioms log_limit
#print axioms half_log
end OMA.S_half_connected_spanning_subgraphs.Isolation
