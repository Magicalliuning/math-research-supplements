import SerreUniformity.TwoBranches
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# Integral specialization of two polynomial graph identities

For a monic bivariate integer polynomial of degree at most p+1 in Y,
two identities in (ZMod p)[X] suffice to determine the entire fibre
above each integer m after reduction modulo p.
-/
open Polynomial
open scoped Polynomial.Bivariate
namespace SerreUniformity

def PrimeGraphIdentities (p : ℕ) (P : ℤ[X][Y]) : Prop :=
  let Q := P.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  P.natDegree ≤ p + 1 ∧ aevalAeval (X : (ZMod p)[X]) (X ^ p) Q = 0 ∧
    aevalAeval ((X : (ZMod p)[X]) ^ p) X Q = 0

theorem specialize_graphs {p : ℕ} (hp : p.Prime) {P : ℤ[X][Y]}
    (hm : P.Monic) (hg : PrimeGraphIdentities p P) (m : ℤ) :
    (P.map (evalRingHom m)).map (Int.castRingHom (ZMod p)) =
      (X - C (m : ZMod p)) ^ (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let g := Polynomial.mapRingHom f
  let Q := P.map g
  obtain ⟨hdeg, h1, h2⟩ := hg
  have hQ : Q = (Y - C (X ^ p)) * (Y ^ p - C X) :=
    two_graphs hp.one_lt (hm.map g) ((hm.natDegree_map g).le.trans hdeg) h1 h2
  have he : f.comp (evalRingHom m) = (evalRingHom (m : ZMod p)).comp g := by
    apply RingHom.ext
    intro a
    change f (a.eval m) = (a.map f).eval (f m)
    rw [eval_map_apply]
  change (P.map (evalRingHom m)).map f = _
  rw [Polynomial.map_map, he, ← Polynomial.map_map]
  change Q.map (evalRingHom (m : ZMod p)) = _
  rw [hQ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_X, map_C,
      Polynomial.map_pow, map_X, map_C]
  simp only [coe_evalRingHom, eval_pow, eval_X, ZMod.pow_card]
  rw [pow_succ' (X - C (m : ZMod p)), sub_pow_char, ← C_pow, ZMod.pow_card]

#print axioms specialize_graphs
end SerreUniformity
