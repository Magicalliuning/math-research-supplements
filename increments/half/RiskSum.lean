import GroupRisk

/-! Double-count finite events. No distributional independence is
required between the groups of vertices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset Cuts Retain FairStates Join
open scoped Classical
variable {n L : ℕ} {G : SimpleGraph (Fin n)} {X : Finset (Fin n)}

noncomputable def mean (G : SimpleGraph (Fin n)) (f : SimpleGraph (Fin n) → ℝ) :=
  (∑ F ∈ Set.toFinset {A | A ≤ G}, f F) / 2^G.edgeSet.ncard

lemma mean_events {ι : Type} (G : SimpleGraph (Fin n)) (S : Finset ι)
    (P : ι → SimpleGraph (Fin n) → Prop) :
    mean G (fun F => ((S.filter (fun i => P i F)).card:ℝ)) = ∑ i ∈ S, pr G (P i) := by
  unfold mean
  have he (F : SimpleGraph (Fin n)) :
      ((S.filter (fun i => P i F)).card:ℝ) = ∑ i ∈ S, if P i F then (1:ℝ) else 0 := by
    rw [sum_boole]
  simp_rw [he]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← div_eq_mul_inv,sum_boole]
  unfold pr ways
  have hh : (Set.toFinset {A | A ≤ G}).filter (P i) =
      Set.toFinset {A | A ≤ G ∧ P i A} := by
    ext A
    simp only [mem_filter,Set.mem_toFinset,Set.mem_ofPred_eq]
  rw [hh,← Set.ncard_eq_toFinset_card' {A | A ≤ G ∧ P i A}]

lemma mean_const (G : SimpleGraph (Fin n)) (a : ℝ) :
    mean G (fun _ => a)=a := by
  unfold mean
  rw [sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card',all_count,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

lemma mean_add (G : SimpleGraph (Fin n)) (f g : SimpleGraph (Fin n) → ℝ) :
    mean G (fun F => f F+g F)=mean G f+mean G g := by
  unfold mean
  rw [sum_add_distrib,add_div]

lemma mean_scale (G : SimpleGraph (Fin n)) (a : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    mean G (fun F => a*f F)=a*mean G f := by
  unfold mean
  rw [← mul_sum,mul_div_assoc]

lemma mean_le (G : SimpleGraph (Fin n)) {f g : SimpleGraph (Fin n) → ℝ}
    (h : ∀ F, f F ≤ g F) : mean G f ≤ mean G g := by
  unfold mean
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem mean_risk (G : SimpleGraph (Fin n)) (hL : 0<L)
    {B : Family n} (hd : (B : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hx : ∀ J ∈ B, J ⊆ X) :
    (L:ℝ)*(∑ J ∈ B, pr G (risk J)) ≤
      6*X.card + 3*L*mean G (fun F => ((low F X (L*L)).card:ℝ)) +
      2*L*mean G (fun F => ((cuts F (univ \ X)).card:ℝ)) := by
  have h (F : SimpleGraph (Fin n)) :
      (L:ℝ)*((B.filter (fun J => risk J F)).card:ℝ) ≤
        6*X.card + 3*L*((low F X (L*L)).card:ℝ) +
        2*L*((cuts F (univ \ X)).card:ℝ) := by exact_mod_cast group_cost F hL hd hx
  have hb := mean_le G h
  rw [mean_scale,mean_add,mean_add,mean_const,mean_scale,mean_scale,
    mean_events G B risk] at hb
  exact hb

#print axioms mean_events
#print axioms mean_risk
end OMA.S_half_connected_spanning_subgraphs.Dom
