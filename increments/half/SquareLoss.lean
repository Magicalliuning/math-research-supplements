import RootFactor
import Mathlib.Algebra.BigOperators.Field

/-! In maximum degree at least five, the quadratic term in the logarithm
can pay the cost of deleting the root. -/
namespace OMA.S_half_connected_spanning_subgraphs.Isolation
open SimpleGraph Finset Tune Frontier
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r i : Fin n}

noncomputable def squares (G : SimpleGraph (Fin n)) (r : Fin n) :=
  ∑ i ∈ rest r, (step (G.degree i))^2

lemma vertex_bill (h : G.degree i ≤ G.degree r) :
    let p := step (G.degree r)
    let x := step (G.degree i)
    p * localLoss G r i ≤ (x^2-p*x)/2 +
      (if i ∈ G.neighborFinset r then 2*p^2 else 0) := by
  dsimp only
  have hp := step_pos (G.degree r)
  have hx := step_pos (G.degree i)
  unfold localLoss
  split
  · nlinarith only [sq_nonneg (step (G.degree i)-2*step (G.degree r)),mul_pos hp hx]
  nlinarith only [mul_le_mul_of_nonneg_right (step_mono h) hx.le]

lemma total_bill (hm : ∀ i, G.degree i ≤ G.degree r) :
    let p := step (G.degree r)
    p * totalLoss G r ≤ (squares G r - p * (mass G-p))/2 + G.degree r*(2*p^2) := by
  let p := step (G.degree r)
  have h := sum_le_sum (s:=rest r) (fun i _ => vertex_bill (hm i))
  rw [sum_add_distrib,← mul_sum,← Finset.sum_div,sum_sub_distrib,← mul_sum,← sum_filter,
    internal_count,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree] at h
  have he : ∑ i ∈ rest r,step (G.degree i)=mass G-p :=
    eq_sub_of_add_eq (sum_erase_add univ (fun i => step (G.degree i)) (mem_univ r))
  rw [he] at h
  exact h

lemma degree_decay {d : ℕ} (hd : 5≤d) : (4*(d:ℝ)+1)*step d < 2/3 := by
  induction d,hd using Nat.le_induction with
  | base => norm_num [step]
  | succ d hd ih =>
    have hh : (5:ℝ) ≤ d := by exact_mod_cast hd
    have hp := step_pos d
    rw [Nat.cast_add_one,step_succ]
    nlinarith only [ih,hp,mul_le_mul_of_nonneg_right hh hp.le]

theorem strict_bill (hm : ∀ i, G.degree i ≤ G.degree r)
    (hd : 5 ≤ G.degree r) (hs : 2/3 ≤ mass G) :
    step (G.degree r)*totalLoss G r < squares G r/2 := by
  have h := total_bill hm
  dsimp only at h
  have hh := (degree_decay hd).trans_le hs
  linarith only [h,mul_lt_mul_of_pos_left hh (step_pos (G.degree r))]

#print axioms vertex_bill
#print axioms total_bill
#print axioms strict_bill
end OMA.S_half_connected_spanning_subgraphs.Isolation
