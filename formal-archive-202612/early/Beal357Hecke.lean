import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.LinearCombination

/-! Terminal comparison at 29 in Peter Chocian, arXiv:2609.26996,
equations (38)–(40). The four trace quadratics and the six Hecke or
character factors are inputs. The matrix calculation and exclusion of
a common root hold over every extension field of `ZMod 7`. -/

namespace Beal357Hecke

abbrev F := ZMod 7

/-- Coefficients `(u,v)` represent `X² + uX + v`. -/
def curves : List (F × F) := [(6, 6), (6, 4), (0, 4), (2, 3)]

/-- Coefficients `(s,d,e)` represent `sX² + dX + e`. -/
def packets : List (F × F × F) :=
  [(0, 1, 0), (1, 0, 0), (1, 5, 2), (1, 3, 4), (0, 1, -2), (0, 1, -5)]

/-- Multiplying `D X + E` at the two roots of the monic quadratic
gives `E² − u D E + v D²`, also when the roots coincide. -/
def resultant (curve : F × F) (packet : F × F × F) : F :=
  let D := packet.2.1 - packet.1 * curve.1
  let E := packet.2.2 - packet.1 * curve.2
  E ^ 2 - curve.1 * D * E + curve.2 * D ^ 2

theorem matrix :
    curves.map (fun c => packets.map (resultant c)) =
      [[6, 1, 5, 1, 1, 5], [4, 2, 3, 1, 6, 3],
       [4, 2, 6, 1, 1, 1], [3, 2, 6, 2, 4, 3]] := by decide

theorem entries_nonzero :
    ∀ c ∈ curves, ∀ g ∈ packets, resultant c g ≠ 0 := by
  simp only [curves, packets, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  decide

theorem no_common_root {K : Type*} [Field K] (f : F →+* K)
    {c : F × F} {g : F × F × F} (hc : c ∈ curves) (hg : g ∈ packets)
    (t : K) (ht : t ^ 2 + f c.1 * t + f c.2 = 0) :
    f g.1 * t ^ 2 + f g.2.1 * t + f g.2.2 ≠ 0 := by
  intro h
  let D := f g.2.1 - f g.1 * f c.1
  let E := f g.2.2 - f g.1 * f c.2
  have linear : D * t + E = 0 := by
    dsimp [D, E]
    linear_combination h - f g.1 * ht
  have zero : E ^ 2 - f c.1 * D * E + f c.2 * D ^ 2 = 0 := by
    linear_combination D ^ 2 * ht + (E - D * t - f c.1 * D) * linear
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply entries_nonzero c hc g hg
  apply f.injective
  simpa only [resultant, map_add, map_sub, map_mul, map_pow, map_zero] using zero

end Beal357Hecke
