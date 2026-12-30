import AllCuts

/-! The supporting lines at the integer breakpoints, cleared of
denominators. In particular the inequalities for half-connected graphs
use only natural numbers computed from r, j, C, B and the edge count. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n r : ℕ} {G : Graph n} {s t : Fin n}

lemma stride {d : ℝ} (hd : 0 < d) (j k : ℕ) :
    line d (1-j/d) (k+1) - line d (1-j/d) k =
      ((j:ℝ)-k)*(d/(d+1))^k/(d*(d+1)) := by
  unfold line
  rw [pow_succ]
  push_cast
  have h : 0 < d+1 := by positivity
  field_simp
  ring

lemma max_line {d : ℝ} (hd : 0 < d) (j k : ℕ) :
    line d (1-j/d) k ≤ (d/(d+1))^j := by
  have hj : line d (1-j/d) j = (d/(d+1))^j := by rw [line,sub_add_cancel,one_mul]
  rw [← hj]
  rcases Nat.le_total k j with h|h
  · refine Nat.decreasingInduction' (P := fun a => line d (1-j/d) a ≤ line d (1-j/d) j)
      ?_ h le_rfl
    intro a ha _ ih
    apply le_trans _ ih
    rw [← sub_nonneg,stride hd]
    have h' : 0 ≤ (j:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast ha.le)
    positivity
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply le_trans _ ih
    rw [← sub_nonpos,stride hd]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hk)) (by positivity))
      (by positivity)

theorem facet (hst : s ≠ t) (hr : 2 ≤ r)
    (h : CutAtLeast G s t r) (j : ℕ) :
    let d : ℝ := 2^r-1
    ((splitSet G s t).ncard:ℝ) + (1-j/d) * connectingCount G <
      (2:ℝ)^G.edgeSet.ncard * (d/(d+1))^j := by
  have hr' : 0 < r := by omega
  have hd : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hr'.ne')
  obtain ⟨k,_,hk⟩ := simple_envelope hst hr' h (1-j/(2^r-1))
  exact (hk hr).trans_le (mul_le_mul_of_nonneg_left (max_line hd _ _) (by positivity))

lemma clear_facet {B C N d : ℝ} {j : ℕ} (hd : 0 < d)
    (h : B + (1-j/d)*C < N*(d/(d+1))^j) :
    (d+1)^j*(d*B+d*C) < (d+1)^j*(j*C) + d^(j+1)*N := by
  have h₀ : 0 < d+1 := by positivity
  rw [div_pow] at h
  field_simp at h
  rw [pow_succ]
  linarith only [h]

theorem integer_facet (hst : s ≠ t) (hr : 2 ≤ r)
    (h : CutAtLeast G s t r) (j : ℕ) :
    let d := 2^r-1
    let C := connectingCount G
    let B := (splitSet G s t).ncard
    (d+1)^j*(d*B+d*C) < (d+1)^j*(j*C) + d^(j+1)*2^G.edgeSet.ncard := by
  have hd : 0 < (2:ℝ)^r-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hh := clear_facet hd (facet hst hr h j)
  dsimp only
  have heq : (2:ℝ)^r-1 = (↑((2:ℕ)^r-1):ℝ) := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [heq] at hh
  exact_mod_cast hh

theorem half_facet (hh : IsHalfConnected G) (hst : s ≠ t) (hr : 2 ≤ r)
    (h : CutAtLeast G s t r) (j : ℕ) :
    let d := 2^r-1
    let N := 2^G.edgeSet.ncard
    let B := (splitSet G s t).ncard
    (d+1)^j*(2*d*B+d*N) < ((d+1)^j*j + 2*d^(j+1))*N := by
  have ha := integer_facet hst hr h j
  unfold IsHalfConnected at hh
  dsimp only at ha ⊢
  rw [← hh] at ha ⊢
  linarith only [ha]

#print axioms facet
#print axioms integer_facet
#print axioms half_facet
end OMA.S_half_connected_spanning_subgraphs.CutFlower
