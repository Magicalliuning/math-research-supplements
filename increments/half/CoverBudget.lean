import HalfSides

/-! A vertex-cover bound with an explicit saving over the isolation
bound. A variant permits any number of edges off the cover. -/
namespace OMA.S_half_connected_spanning_subgraphs.Impure
open SimpleGraph Finset Frontier Real
open scoped Classical
variable {n r t e y : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}

lemma algebraic_budget (hr : 80≤r) (hp : 2^r≤2*t → 2^r≤256*(e+r*y+3))
    (hm : (t:ℝ)+y<2^r*log 2+4*e) :
    (2:ℝ)^r+256*r*t < 256*r*2^r*log 2 + 768 + (1024*r+256)*e := by
  have hr' : (80:ℝ) ≤ r := by exact_mod_cast hr
  by_cases h : 2^r≤2*t
  · have he : (2:ℝ)^r≤256*(e+(r:ℝ)*y+3) := by exact_mod_cast hp h
    linarith only [he,mul_lt_mul_of_pos_left hm (show (0:ℝ)<r by linarith)]
  have hs : 2*(t:ℝ)<2^r := by exact_mod_cast lt_of_not_ge h
  have h1 : (2/3:ℝ)<log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : (0:ℝ)<r := by linarith
  have hpos : (0:ℝ)<2^r := by positivity
  linarith only [hpos,mul_lt_mul_of_pos_left hs h2,mul_lt_mul_of_pos_left h1
    (by positivity : (0:ℝ)<(r:ℝ)*2^r),mul_le_mul_of_nonneg_right hr'
    (by positivity : (0:ℝ)≤2^r),show (0:ℝ)≤(1024*(r:ℝ)+256)*e by positivity]

theorem edge_budget (hg : IsHalfConnected G) (hr : 80≤(Uᶜ).card) :
    (2:ℝ)^(Uᶜ).card+256*(Uᶜ).card*U.card <
      256*(Uᶜ).card*2^(Uᶜ).card*log 2+768+(1024*(Uᶜ).card+256)*(interior G U).edgeSet.ncard := by
  have hn : 4≤n := by rw [card_compl,Fintype.card_fin] at hr;omega
  exact algebraic_budget hr (fun h => external_load hg hr h) (count_losses hn hg U)

theorem cover (hg : IsHalfConnected G) (hr : 80≤(Uᶜ).card)
    (hs : ∀ i∈U, ∀ j∈U, ¬G.Adj i j) :
    (U.card:ℝ) < 2^(Uᶜ).card*log 2 - (2^(Uᶜ).card-768)/(256*(Uᶜ).card) := by
  have hh := edge_budget hg hr
  have he : interior G U=⊥ := by
    ext i j
    exact iff_of_false (fun h => hs _ h.2.1 _ h.2.2 h.1) (fun h => h.elim)
  rw [he,edgeSet_bot,Set.ncard_empty,Nat.cast_zero,mul_zero,add_zero] at hh
  have hp : (0:ℝ)<(Uᶜ).card := by exact_mod_cast (show 0<(Uᶜ).card by omega)
  rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
  linarith

#print axioms algebraic_budget
#print axioms edge_budget
#print axioms cover
end OMA.S_half_connected_spanning_subgraphs.Impure
