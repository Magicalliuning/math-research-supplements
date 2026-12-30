import DegreeEnvelope

/-! Explicit consequences of the universal product bound. All numerical
comparisons are between integers and use kernel reduction. -/
namespace OMA.S_half_connected_spanning_subgraphs.Frontier
open SimpleGraph Finset Tune Degenerate
open scoped Classical
variable {n D s : ℕ} {G : SimpleGraph (Fin n)}

lemma fail_threshold (hg : IsHalfConnected G) (hD : 1≤D) (ha : 2*G.edgeSet.ncard ≤ D*n)
    (hs : 2*(2^D-1)^s < (2^D)^s) : n ≤ s := by
  by_contra! hn
  have hh := (average_half hg hD ha).trans (pow_le_pow_of_le_one (keep_ge D) (keep_le D)
    (show s ≤ n-1 by omega))
  have hp : (2:ℝ)*((2:ℝ)^D-1)^s < ((2:ℝ)^D)^s := by
    have he := Nat.cast_lt (α:=ℝ) |>.mpr hs
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.two_pow_pos _),
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow,Nat.cast_pow] at he
    exact he
  have he : keep D = ((2:ℝ)^D-1)/2^D := by
    unfold keep step;rw [one_div_pow];field_simp
  rw [he,div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hh
  linarith

theorem avg4 (h : IsHalfConnected G) (ha : 2*G.edgeSet.ncard ≤ 4*n) : n ≤ 11 :=
  fail_threshold h (by decide : 1 ≤ 4) ha (by decide +kernel)

theorem avg5 (h : IsHalfConnected G) (ha : 2*G.edgeSet.ncard ≤ 5*n) : n ≤ 22 :=
  fail_threshold h (by decide : 1 ≤ 5) ha (by decide +kernel)

theorem avg6 (h : IsHalfConnected G) (ha : 2*G.edgeSet.ncard ≤ 6*n) : n ≤ 45 :=
  fail_threshold h (by decide : 1 ≤ 6) ha (by decide +kernel)

theorem avg7 (h : IsHalfConnected G) (ha : 2*G.edgeSet.ncard ≤ 7*n) : n ≤ 89 :=
  fail_threshold h (by decide : 1 ≤ 7) ha (by decide +kernel)

theorem avg8 (h : IsHalfConnected G) (ha : 2*G.edgeSet.ncard ≤ 8*n) : n ≤ 178 :=
  fail_threshold h (by decide : 1 ≤ 8) ha (by decide +kernel)

theorem avg10 (h : IsHalfConnected G) (ha : 2*G.edgeSet.ncard ≤ 10*n) : n ≤ 710 :=
  fail_threshold h (by decide : 1 ≤ 10) ha (by decide +kernel)

theorem edge_floor (h : IsHalfConnected G) (hn : 12≤n) : 2*n+1 ≤ G.edgeSet.ncard := by
  by_contra! hh
  have := avg4 h (by omega)
  omega

#print axioms fail_threshold
#print axioms avg4
#print axioms avg5
#print axioms avg6
#print axioms avg7
#print axioms avg8
#print axioms avg10
#print axioms edge_floor
end OMA.S_half_connected_spanning_subgraphs.Frontier
