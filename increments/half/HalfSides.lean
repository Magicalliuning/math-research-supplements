import SetClones

/-! An exterior vertex with no same-side edges is either a full twin
or misses at least one old neighbor. -/
namespace OMA.S_half_connected_spanning_subgraphs.Impure
open SimpleGraph Finset Frontier PowerTable Tune Lift Isolation Real
open scoped Classical
variable {n r t : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {v : Fin n}

lemma empty_neighbors (hv : v∈U) (hd : (interior G U).degree v=0) :
    G.neighborFinset v ⊆ Uᶜ := by
  rw [← card_neighborFinset_eq_degree,card_eq_zero] at hd
  intro w hw
  rw [mem_compl]
  intro h
  have he : w∈(interior G U).neighborFinset v :=
    (mem_neighborFinset _ _ _).mpr ⟨(mem_neighborFinset _ _ _).mp hw,hv,h⟩
  rw [hd] at he
  exact notMem_empty _ he

lemma missed (hv : v∈bad G U) (hd : (interior G U).degree v=0) :
    G.degree v<(Uᶜ).card := by
  obtain ⟨hi,he⟩ := mem_filter.mp hv
  rw [← card_neighborFinset_eq_degree]
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨empty_neighbors hi hd,he⟩)

lemma loss_each (G : SimpleGraph (Fin n)) (hv : v∈U) :
    1+(if v∈bad G U then (1:ℝ) else 0) ≤
      2^(Uᶜ).card*step (G.degree v)+2*(interior G U).degree v := by
  have h0 : (0:ℝ)≤2^(Uᶜ).card*step (G.degree v) :=
    mul_nonneg (by positivity) (step_pos _).le
  by_cases hd : (interior G U).degree v=0
  · have hs : G.degree v≤(Uᶜ).card := by
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card (empty_neighbors hv hd)
    have he : (2:ℝ)^(Uᶜ).card*step (G.degree v) =
        2^((Uᶜ).card-G.degree v) := by
      rw [step,one_div_pow,← div_eq_mul_one_div,div_eq_iff (by positivity),
        ← pow_add,Nat.sub_add_cancel hs]
    rw [he,hd,Nat.cast_zero,mul_zero,add_zero]
    split
    · rename_i hh
      have h := missed hh hd
      have h1 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
        (show 1≤(Uᶜ).card-G.degree v by omega)
      linarith
    rw [add_zero]
    exact one_le_pow₀ (by norm_num)
  have hp : 1≤((interior G U).degree v:ℝ) := by
    exact_mod_cast (show 1 ≤ (interior G U).degree v by omega)
  split <;> linarith

lemma interior_degrees (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    ∑ i∈U, (interior G U).degree i ≤ 2*(interior G U).edgeSet.ncard := by
  rw [← sum_degrees]
  exact sum_le_sum_of_subset (subset_univ _)

theorem count_losses (hn : 4≤n) (hg : IsHalfConnected G) (U : Finset (Fin n)) :
    (U.card:ℝ)+(bad G U).card <
      (2:ℝ)^(Uᶜ).card*log 2 + 4*(interior G U).edgeSet.ncard := by
  have h := sum_le_sum (s:=U) (fun i hi => loss_each G hi)
  have hb : U.filter (fun i => i ∈ bad G U)=bad G U := by
    ext i; simp only [mem_filter,bad];tauto
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,hb,sum_add_distrib,
    ← mul_sum,← mul_sum,← Nat.cast_sum] at h
  have hs : ∑ i∈U,step (G.degree i) < log 2 := by
    refine lt_of_le_of_lt ?_ (half_log hn hg)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (step_pos _).le)
  have hd := (Nat.cast_le (α:=ℝ)).mpr (interior_degrees G U)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hd
  have hh := mul_lt_mul_of_pos_left hs (by positivity : (0:ℝ)<2^(Uᶜ).card)
  exact h.trans_lt (by linarith only [hd,hh])

lemma complete_losses (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (h : ∀ i∈U, out G U i=(Uᶜ).card) :
    (bad G U).card ≤ 2*(interior G U).edgeSet.ncard := by
  have hl (i : Fin n) (hi : i∈bad G U) : 1≤(interior G U).degree i := by
    by_contra! hh
    have hm := missed hi (by omega)
    have he := h i (mem_filter.mp hi).1
    have hu : out G U i ≤ G.degree i := by
      rw [out,← card_neighborFinset_eq_degree]
      exact card_le_card sdiff_subset
    omega
  have hs := sum_le_sum hl
  rw [sum_const,smul_eq_mul,mul_one] at hs
  exact hs.trans ((sum_le_sum_of_subset (filter_subset _ _)).trans (interior_degrees G U))

theorem complete_internal (hr : 80≤r) (ht : r≤t) {H : SimpleGraph (Fin (r+t))}
    (hd : Clone.denseSide (r:=r) (t:=t) H) (hg : IsHalfConnected H) :
    2^r ≤ 256*((2*r+1)*Lift.internal r t H+3) := by
  let S := exterior r t
  have hc : S.card=t := by rw [show S=exterior r t from rfl,exterior,card_map,card_univ,Fintype.card_fin]
  have he : (Sᶜ).card=r := by rw [card_compl,Fintype.card_fin,hc];omega
  have hx : 2^r≤2*t := by
    have h := Clone.cross_log (by omega) ht hd hg
    have hp : (4:ℝ)≤2^r := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤r by omega))
    have hm : (2:ℝ)^r ≤ 2*t := by
      nlinarith only [h,hp,mul_le_mul_of_nonneg_left
        (show (2/3:ℝ)≤log 2 by linarith [Real.log_two_gt_d9])
        (show (0:ℝ)≤2^r-1 by linarith)]
    exact_mod_cast hm
  have hh := external_load (U:=S) hg (by rw [he];exact hr) (by rw [he,hc];exact hx)
  rw [he] at hh
  have hs := complete_losses H S (fun i hi => by rw [he]; exact cross_degree hd i hi)
  unfold Lift.internal
  change 2^r≤256*((2*r+1)*(interior H S).edgeSet.ncard+3)
  nlinarith only [hh,Nat.mul_le_mul_left r hs]

#print axioms missed
#print axioms count_losses
#print axioms complete_losses
#print axioms complete_internal
end OMA.S_half_connected_spanning_subgraphs.Impure
