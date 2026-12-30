import DoubleStar

/-! An adjacent duplicate of a vertex with positive degree never lowers
all-terminal reliability at one half. Strictness holds for connected hosts
when that vertex has at least two neighbors. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Join Phase NoSelfNesting FairStates
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

noncomputable def baseCount (G : SimpleGraph (Fin n)) (V U : Finset (Fin n)) :=
  (if V=∅ then 0 else win G U) + (win G U+(if U=∅ then win G V else 0))

lemma lower (a : Fin n) (G : SimpleGraph (Fin n)) (V U : Finset (Fin n)) :
    baseCount G V U ≤ closed G V U+opened G V U :=
  Nat.add_le_add (closed_floor G V U) (open_floor a G V U)

lemma base_sum (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∑ V∈S.powerset, ∑ U∈S.powerset, baseCount G V U =
      2^(S.card+1)*connectingCount (spoke G S) := by
  let C := connectingCount (spoke G S)
  have h (V) : (∑ U∈S.powerset, baseCount G V U) =
      (if V=∅ then 0 else C)+(C+win G V) := by
    unfold baseCount C
    rw [sum_add_distrib,sum_add_distrib,sum_ite_irrel,sum_const_zero,
      sum_ite_eq',if_pos (empty_mem_powerset S),single_count]
  have hm : (∑ V∈S.powerset, if V=∅ then 0 else C)+C = 2^S.card*C := by
    calc
      _ = (∑ V∈S.powerset, if V=∅ then 0 else C) +
          ∑ V∈S.powerset, if V=∅ then C else 0 := by
            rw [sum_ite_eq',if_pos (empty_mem_powerset S)]
      _ = ∑ _V∈S.powerset,C := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro V _
        split <;> simp
      _ = _ := by rw [sum_const,smul_eq_mul,card_powerset]
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_powerset,← single_count,pow_succ]
  change _ + (2^S.card*C+C)=_ * C
  rw [mul_right_comm (2^S.card)]
  omega

theorem monotone_count (a : Fin n) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    2^(S.card+1)*connectingCount (spoke G S) ≤ connectingCount (twins G S) := by
  rw [← base_sum,twin_sum]
  exact sum_le_sum (fun V _ => sum_le_sum (fun U _ => lower a G V U))

theorem strict_count (hg : (spoke G S).Connected) (hs : 2≤S.card) :
    2^(S.card+1)*connectingCount (spoke G S) < connectingCount (twins G S) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  rw [← base_sum,twin_sum]
  refine sum_lt_sum (fun V _ => sum_le_sum (fun U _ => lower x G V U))
    ⟨S,mem_powerset_self _,?_⟩
  refine sum_lt_sum (fun U _ => lower x G S U)
    ⟨{x},mem_powerset.mpr (singleton_subset_iff.mpr hx),?_⟩
  unfold baseCount
  rw [if_neg (singleton_ne_empty x),add_zero]
  exact Nat.add_lt_add_of_le_of_lt (closed_floor _ _ _) (extra hg hx hy hxy)

lemma ratio_iff (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    rel (spoke G S)<rel (twins G S) ↔
      2^(S.card+1)*connectingCount (spoke G S)<connectingCount (twins G S) := by
  change (connectingCount (spoke G S):ℝ) / 2^(spoke G S).edgeSet.ncard <
      (connectingCount (twins G S):ℝ) / 2^(twins G S).edgeSet.ncard ↔ _
  have he : (2:ℝ)^(twins G S).edgeSet.ncard =
      2^(S.card+1)*2^(spoke G S).edgeSet.ncard := by exact_mod_cast twin_total G S
  rw [he,div_lt_div_iff₀ (by positivity) (by positivity),← mul_assoc,
    mul_lt_mul_iff_of_pos_right (by positivity),mul_comm]
  norm_cast

theorem strict (hg : (spoke G S).Connected) (hs : 2≤S.card) :
    rel (spoke G S)<rel (twins G S) :=
  (ratio_iff G S).mpr (strict_count hg hs)

theorem monotone (a : Fin n) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    rel (spoke G S) ≤ rel (twins G S) := by
  change (connectingCount (spoke G S):ℝ) / 2^(spoke G S).edgeSet.ncard ≤
      (connectingCount (twins G S):ℝ) / 2^(twins G S).edgeSet.ncard
  have he : (2:ℝ)^(twins G S).edgeSet.ncard =
      2^(S.card+1)*2^(spoke G S).edgeSet.ncard := by exact_mod_cast twin_total G S
  rw [he,div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,
    mul_le_mul_iff_of_pos_right (by positivity),mul_comm]
  exact_mod_cast monotone_count a G S

#print axioms base_sum
#print axioms monotone_count
#print axioms strict_count
#print axioms strict
#print axioms monotone
end OMA.S_half_connected_spanning_subgraphs.Clone
