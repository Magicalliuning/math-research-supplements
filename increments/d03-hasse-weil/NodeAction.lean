import Tangent

/-!
# Frobenius on the smooth points of a nodal cubic

The coordinate 1 + d x/y and its group law are from the gln module
AbelianVarieties.EllipticCurves.SingularCubicTorsion (Apache-2.0).
Here we compute the Frobenius action even when the two tangent directions
are exchanged, without choosing a rational splitting over the residue field.
-/

namespace TwoPrime
open scoped Classical
open WeierstrassCurve Map

variable {L : Type} [Field L]
noncomputable section

abbrev node (d : L) : WeierstrassCurve L := ⟨d, 0, 0, 0, 0⟩

def tor {d : L} (P : (node d).toAffine.Point) : L := 1 + d * (xc P / yc P)

theorem tor_add {d : L} (P Q : (node d).toAffine.Point) :
    tor (P + Q) = tor P * tor Q := by
  unfold tor
  rw [node_add P Q]
  ring

theorem tor_smul {d : L} (P : (node d).toAffine.Point) (n : ℕ) :
    tor (n • P) = tor P ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero]
    change 1 + d * ((0 : L) / 0) = 1
    simp
  | succ n ih => rw [succ_nsmul, tor_add, ih, pow_succ]

theorem tor_eq_one {d : L} (hd : d ≠ 0) (P : (node d).toAffine.Point) (h : tor P = 1) :
    P = 0 := by
  by_contra hn
  obtain ⟨hx,hy,_⟩ := node_ne_zero hn
  exact mul_ne_zero hd (div_ne_zero hx hy) (add_eq_left.mp h)

theorem tor_inj {d : L} (hd : d ≠ 0) {P Q : (node d).toAffine.Point}
    (h : tor P = tor Q) : P = Q := by
  apply sub_eq_zero.mp
  apply tor_eq_one hd
  rw [sub_eq_add_neg, tor_add, h, ← tor_add, add_neg_cancel]
  change 1 + d * ((0 : L) / 0) = 1
  simp

theorem tor_inverse {d x y : L} (h : y ≠ 0) (h' : y - d * x ≠ 0) :
    (1 + d * (x / (y - d*x))) * (1 + -d * (x / y)) = 1 := by
  field_simp
  ring

variable {k : Type} [Field k] [Fintype k] [Algebra k L] [IsAlgClosed L]

theorem frob_node (a b : k) (δ : ℤ) (hd : |δ| = 1)
    (he : lpoly (⟨a,b,0,0,0⟩ : WeierstrassCurve k) = 1 - Polynomial.C δ * Polynomial.X)
    (P Q : ((⟨a,b,0,0,0⟩ : WeierstrassCurve k).baseChange L).toAffine.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : xc Q = FiniteField.frobeniusAlgHom k L (xc P))
    (hy : yc Q = FiniteField.frobeniusAlgHom k L (yc P)) :
    Q = ((Nat.card k : ℤ) * δ) • P := by
  obtain ⟨s, hs, hne, sign⟩ := tangent_sign (L := L) a b δ hd he
  let d := algebraMap k L a + 2 * s
  let φ := FiniteField.frobeniusAlgHom k L
  have hn : d ≠ 0 := hne
  let γ : VariableChange L := ⟨1,0,-s,0⟩
  have hchange : (⟨a,b,0,0,0⟩ : WeierstrassCurve k).baseChange L = γ • node d := by
    ext <;> simp [baseChange, WeierstrassCurve.map, node, d, γ, variableChange_def]
    linear_combination -hs
  revert P Q
  rw [hchange]
  intro P Q hp hq hx hy
  obtain ⟨e, coord⟩ := exists_pointEquiv (node d) γ
  have hc (R : (γ • node d).toAffine.Point) (hr : R ≠ 0) :
      xc (e R) = xc R ∧ yc (e R) = yc R - s * xc R := by
    simpa [γ, sub_eq_add_neg] using coord R hr
  have ex : xc (e Q) = φ (xc (e P)) := by rw [(hc _ hp).1, (hc _ hq).1]; exact hx
  have ey : yc (e Q) = φ (yc (e P)) + (φ s - s) * xc (e Q) := by
    rw [(hc _ hp).2, (hc _ hq).2, (hc _ hq).1, map_sub, map_mul, hx, hy]
    change φ (yc P) - s * φ (xc P) = _
    ring
  have ep : e P ≠ 0 := (map_ne_zero_iff e e.injective).mpr hp
  have eq : e Q ≠ 0 := (map_ne_zero_iff e e.injective).mpr hq
  have hpow (x : L) : x ^ Nat.card k = φ x := by rw [Nat.card_eq_fintype_card]; rfl
  apply e.injective
  rw [map_zsmul]
  rcases sign with ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩
  · have hd' : φ d = d := by
      change φ s = s at hs'
      unfold d
      rw [map_add, map_mul, AlgHom.commutes, map_ofNat, hs']
    rw [mul_one, natCast_zsmul]
    apply tor_inj hn
    rw [tor_smul, hpow]
    unfold tor
    change φ s = s at hs'
    rw [map_add, map_one, map_mul, hd', map_div₀, ey, hs', sub_self, zero_mul, add_zero, ex]
  · have hs'' : φ s - s = -d := by
      change φ s = -algebraMap k L a - s at hs'
      unfold d
      rw [hs']
      ring
    have hd' : φ d = -d := by
      change φ s = -algebraMap k L a - s at hs'
      unfold d
      rw [map_add, map_mul, AlgHom.commutes, map_ofNat, hs']
      ring
    rw [mul_neg_one, neg_smul, natCast_zsmul]
    apply eq_neg_of_add_eq_zero_left
    apply tor_eq_one hn
    rw [tor_add, tor_smul, hpow]
    have y0 : φ (yc (e P)) ≠ 0 :=
      (map_ne_zero_iff φ φ.injective).mpr (node_ne_zero ep).2.1
    rw [hs'', neg_mul, ← sub_eq_add_neg] at ey
    have y1 : yc (e Q) ≠ 0 := (node_ne_zero eq).2.1
    rw [ey] at y1
    unfold tor
    rw [ey, map_add, map_one, map_mul, hd', map_div₀, ← ex]
    exact tor_inverse y0 y1

theorem frob_singular (V : WeierstrassCurve k) (hΔ : V.Δ = 0) (δ : ℤ) (hd : |δ| = 1)
    (he : lpoly V = 1 - Polynomial.C δ * Polynomial.X)
    (P Q : (V.baseChange L).toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : xc Q = FiniteField.frobeniusAlgHom k L (xc P))
    (hy : yc Q = FiniteField.frobeniusAlgHom k L (yc P)) :
    Q = ((Nat.card k : ℤ) * δ) • P := by
  obtain ⟨a,b,r,t,rfl⟩ := exists_node hΔ
  rw [lpoly_smul] at he
  revert P Q
  rw [baseChange, ← map_variableChange]
  intro P Q hp hq hx hy
  let A := (⟨a,b,0,0,0⟩ : WeierstrassCurve k).map (algebraMap k L)
  let γ := (⟨1,r,0,t⟩ : VariableChange k).map (algebraMap k L)
  obtain ⟨e, c⟩ := exists_pointEquiv A γ
  have hc (Z : (γ • A).toAffine.Point) (hz : Z ≠ 0) :
      xc (e Z) = xc Z + algebraMap k L r ∧ yc (e Z) = yc Z + algebraMap k L t := by
    simpa [γ, VariableChange.map] using c Z hz
  have ex : xc (e Q) = FiniteField.frobeniusAlgHom k L (xc (e P)) := by
    rw [(hc _ hp).1, (hc _ hq).1, hx, map_add, AlgHom.commutes]
  have ey : yc (e Q) = FiniteField.frobeniusAlgHom k L (yc (e P)) := by
    rw [(hc _ hp).2, (hc _ hq).2, hy, map_add, AlgHom.commutes]
  exact e.injective ((frob_node a b δ hd he (e P) (e Q)
    ((map_ne_zero_iff e e.injective).mpr hp) ((map_ne_zero_iff e e.injective).mpr hq)
    ex ey).trans (map_zsmul e _ _).symm)

end
end TwoPrime

#print axioms TwoPrime.tor_inj
#print axioms TwoPrime.frob_node
#print axioms TwoPrime.frob_singular
