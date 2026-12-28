import EnvelopeFaces

/-! Strict bounds using only integer comparisons, with no floating
point evaluation of powers or logarithms. -/
open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {G : Graph n} {s t : Fin n}

private lemma ratio {a b x y B N : ℕ} (h : a*B < b*N) (hy : 0 < y)
    (hh : y*b ≤ x*a) : y*B < x*N := by
  have h₁ := Nat.mul_lt_mul_of_pos_left h hy
  have h₂ := Nat.mul_le_mul_right N hh
  apply lt_of_mul_lt_mul_left (a := a)
  · linarith
  · exact Nat.zero_le _

theorem six_strict (hh : IsHalfConnected G) (hst : s ≠ t) (h : CutAtLeast G s t 6) :
    10000000000 * (splitSet G s t).ncard < 3493160983 * 2^G.edgeSet.ncard := by
  have hf := half_facet hh hst (by decide : 2 ≤ 6) h 44
  dsimp only at hf
  have ha : (64^44*126) * (splitSet G s t).ncard <
      (2*63^45-19*64^44)*2^G.edgeSet.ncard := by
    norm_num at hf ⊢
    linarith only [hf]
  exact ratio ha (by decide) (by decide)

theorem two_strict (hh : IsHalfConnected G) (hst : s ≠ t) (h : CutAtLeast G s t 2) :
    48 * (splitSet G s t).ncard < 19 * 2^G.edgeSet.ncard := by
  have hf := half_facet hh hst (by decide : 2 ≤ 2) h 2
  dsimp only at hf
  norm_num at hf
  linarith only [hf]

#print axioms six_strict
#print axioms two_strict
end OMA.S_half_connected_spanning_subgraphs.CutFlower
