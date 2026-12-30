import SmallMax

/-! Sharp discrete supporting slopes, including a consequence for the
ordinary planar edge budget without assuming a coloring or drawing. -/
namespace OMA.S_half_connected_spanning_subgraphs.Isolation
open SimpleGraph Finset Tune Frontier Real
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma slope_line (D d : ℕ) : (D:ℝ)+1 ≤ (2:ℝ)^D * step d + d := by
  rcases le_or_gt d D with h|h
  · have he : (2:ℝ)^D*step d=2^(D-d) := by
      rw [step,one_div_pow,← div_eq_mul_one_div,div_eq_iff (by positivity),← pow_add,
        Nat.sub_add_cancel h]
    rw [he]
    have hx := Nat.lt_two_pow_self (n:=D-d)
    exact_mod_cast (show D+1 ≤ 2^(D-d)+d by omega)
  have hx : (D:ℝ)+1≤d := by exact_mod_cast (show D+1≤d from h)
  exact hx.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (step_pos _).le))

theorem edges_log (hn : 4≤n) (hg : High G) (D : ℕ) :
    ((D:ℝ)+1)*n < 2^D * log 2 + 2*G.edgeSet.ncard := by
  have ht := sum_le_sum (s:=univ) (fun i _ => slope_line D (G.degree i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    ← Nat.cast_sum,sum_degrees,Nat.cast_mul,Nat.cast_ofNat,mul_comm (n:ℝ)] at ht
  have he : mass G < log 2 := log_limit hn hg
  exact lt_of_le_of_lt ht (add_lt_add_left (mul_lt_mul_of_pos_left he (by positivity)) _)

theorem edges_floor (hn : 4≤n) (hg : High G) (D m : ℕ)
    (hm : (2:ℝ)^D * log 2 < (m:ℝ)+1) :
    (D+1)*n ≤ m+2*G.edgeSet.ncard := by
  have h1 := edges_log hn hg D
  have h2 : ((D:ℝ)+1)*n < (m:ℝ)+2*G.edgeSet.ncard+1 := by linarith
  have h3 : (D+1)*n < m+2*G.edgeSet.ncard+1 := by exact_mod_cast h2
  omega

theorem planar_budget (hg : High G) (he : G.edgeSet.ncard ≤ 3*n-6) :
    n≤32 := by
  by_cases hn : 4≤n
  · have hm := edges_floor hn hg 6 44 (by norm_num;linarith [Real.log_two_lt_d9])
    omega
  omega

theorem planar_budget_half (hg : IsHalfConnected G) (he : G.edgeSet.ncard ≤ 3*n-6) :
    n≤32 := planar_budget (G:=G) (Eq.ge hg) he

#print axioms slope_line
#print axioms edges_log
#print axioms edges_floor
#print axioms planar_budget_half
end OMA.S_half_connected_spanning_subgraphs.Isolation
