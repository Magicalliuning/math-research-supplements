import Tate

/-!
# Frobenius and the two tangent directions of a nodal cubic

The sign of the linear Euler polynomial decides whether Frobenius
fixes or exchanges the two roots, including in residue characteristic 2.
-/

namespace TwoPrime
open Polynomial WeierstrassCurve

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem residue_fixed [Fintype k] {u : L} (h : FiniteField.frobeniusAlgHom k L u = u) :
    ∃ r : k, algebraMap k L r = u := by
  let P : k[X] := X ^ Fintype.card k - X
  have nz : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card
  have hs : P.Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    unfold P
    rw [FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
    simp
  have hr : u ∈ (P.map (algebraMap k L)).roots := by
    apply (Polynomial.mem_roots (Polynomial.map_ne_zero_iff (algebraMap k L).injective |>.mpr nz)).mpr
    change u ^ Fintype.card k = u at h
    simp [P, IsRoot, h]
  rw [hs.roots_map_of_injective (algebraMap k L).injective] at hr
  obtain ⟨r, _, eq⟩ := Multiset.mem_map.mp hr
  exact ⟨r, eq⟩

/-- V is the singular cubic with its singularity at the origin. -/
theorem tangent_sign [Fintype k] [IsAlgClosed L] (a b : k) (δ : ℤ)
    (hδ : |δ| = 1)
    (he : Map.lpoly (⟨a,b,0,0,0⟩ : WeierstrassCurve k) = 1 - C δ * X) :
    ∃ s : L, s^2 + algebraMap k L a * s - algebraMap k L b = 0 ∧
      algebraMap k L a + 2*s ≠ 0 ∧
      ((δ = 1 ∧ FiniteField.frobeniusAlgHom k L s = s) ∨
       (δ = -1 ∧ FiniteField.frobeniusAlgHom k L s = -algebraMap k L a - s)) := by
  let V : WeierstrassCurve k := ⟨a,b,0,0,0⟩
  let S := {x : k | x ^ 2 + a * x - b = 0}
  have hΔ : V.Δ = 0 := by simp [V, Δ, b₂, b₄, b₆, b₈]
  have hc : V.c₄ ≠ 0 := by
    intro hc
    change Map.lpoly V = _ at he
    rw [Map.lpoly_of_Δ_eq_zero hΔ, ite_eq_left hc] at he
    have e := congrArg (Polynomial.eval 1) he
    simp at e
    have hzero : δ = 0 := by omega
    simp [hzero] at hδ
  have nd : a ^ 2 + 4 * b ≠ 0 := fun h => hc (by simp [V, c₄, b₂, b₄, h])
  have card : Nat.card V.toAffine.Point + S.ncard = Nat.card k + 1 := Map.card_node a b
  have sign : (Nat.card k : ℤ) - Nat.card V.toAffine.Point = δ := by
    change Map.lpoly V = _ at he
    rw [Map.lpoly, ite_eq_left hΔ] at he
    have e := congrArg (Polynomial.eval 1) he
    simpa using e
  have disc (s : L) (h : s^2 + algebraMap k L a * s - algebraMap k L b = 0) :
      algebraMap k L a + 2*s ≠ 0 := by
    intro h0
    apply nd
    apply (algebraMap k L).injective
    rw [map_add, map_pow, map_mul, map_ofNat, map_zero]
    linear_combination (algebraMap k L a + 2*s) * h0 - 4 * h
  by_cases hs : S.Nonempty
  · obtain ⟨t, ht⟩ := hs
    have hpos := Set.ncard_pos (Set.toFinite S) |>.mpr (show S.Nonempty from ⟨t, ht⟩)
    have hnonneg : 0 ≤ δ := by omega
    have hd : δ = 1 := (abs_of_nonneg hnonneg).symm.trans hδ
    let s := algebraMap k L t
    have e : s^2 + algebraMap k L a * s - algebraMap k L b = 0 := by
      simpa [s] using congrArg (algebraMap k L) (show t^2 + a*t - b = 0 from ht)
    exact ⟨s, e, disc s e, Or.inl ⟨hd, (FiniteField.frobeniusAlgHom k L).commutes t⟩⟩
  · have ht : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    have hd : δ = -1 := by rw [ht, Set.ncard_empty] at card; omega
    obtain ⟨s, hr⟩ := IsAlgClosed.exists_root
      (X^2 + C (algebraMap k L a) * X - C (algebraMap k L b) : L[X]) (by
        rw [show Polynomial.degree _ = 2 by compute_degree!]; norm_num)
    have e : s^2 + algebraMap k L a * s - algebraMap k L b = 0 := by simpa [IsRoot] using hr
    let φ := FiniteField.frobeniusAlgHom k L
    have ne : φ s ≠ s := by
      intro h
      obtain ⟨t, rfl⟩ := residue_fixed h
      apply hs
      refine ⟨t, ?_⟩
      change t^2 + a*t - b = 0
      apply (algebraMap k L).injective
      simpa using e
    have e' : (φ s)^2 + algebraMap k L a * φ s - algebraMap k L b = 0 := by
      simpa using congrArg φ e
    have hz : (φ s - s) * (φ s + algebraMap k L a + s) = 0 := by linear_combination e' - e
    have eq := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ne)
    refine ⟨s, e, disc s e, Or.inr ⟨hd, ?_⟩⟩
    change φ s = _
    linear_combination eq

end TwoPrime

#print axioms TwoPrime.residue_fixed
#print axioms TwoPrime.tangent_sign
