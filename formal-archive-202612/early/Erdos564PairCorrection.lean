import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# A test for the symmetric pair correction on a set of triples

All sums below are in the two-element field. On a vertex set with a chosen vertex,
the four-face parity vanishes on every tetrahedron exactly when the triple table
is the sum of a symmetric pair table on its three edges. Values on repeated vertices
are immaterial. The proof explicitly recovers the pair table from a single anchor.
-/
namespace Erdos564PairCorrection
abbrev Bit := ZMod 2
variable {V : Type*}

def boundary (g : V → V → Bit) (x y z : V) : Bit := g x y + g x z + g y z

def faces (h : V → V → V → Bit) (a b c d : V) : Bit :=
  h b c d + h a c d + h a b d + h a b c

private theorem double_zero (t : Bit) : t + t = 0 := by
  rw [← two_mul]; change (0 : Bit) * t = 0; rw [zero_mul]

theorem faces_boundary (g : V → V → Bit) (a b c d : V) : faces (boundary g) a b c d = 0 := by
  unfold faces boundary
  calc
    _ = (g a b + g a b) + (g a c + g a c) + (g a d + g a d) +
        (g b c + g b c) + (g b d + g b d) + (g c d + g c d) := by ac_rfl
    _ = 0 := by simp [double_zero]

theorem correction_iff {S : Set V} {o : V} (ho : o ∈ S) (h : V → V → V → Bit)
    (swap₁ : ∀ x y z, h x y z = h y x z) (swap₂ : ∀ x y z, h x y z = h x z y) :
    (∃ g : V → V → Bit, (∀ x y, g x y = g y x) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → h x y z = boundary g x y z) ↔
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → faces h a b c d = 0) := by
  classical
  constructor
  · rintro ⟨g,_,valid⟩ a ha b hb c hc d hd hab hac had hbc hbd hcd
    unfold faces
    rw [valid b hb c hc d hd hbc hbd hcd, valid a ha c hc d hd hac had hcd,
      valid a ha b hb d hd hab had hbd, valid a ha b hb c hc hab hac hbc]
    exact faces_boundary g a b c d
  · intro vanish
    let g := fun x y => if x=o ∨ y=o then 0 else h o x y
    refine ⟨g, fun x y => ?_, ?_⟩
    · by_cases hx : x=o <;> by_cases hy : y=o <;> simp [g,hx,hy,swap₂ o x y]
    · intro x hx y hy z hz hxy hxz hyz
      by_cases hxo : x=o
      · subst x; simp [g,boundary,Ne.symm hxy,Ne.symm hxz]
      by_cases hyo : y=o
      · subst y; simp [g,boundary,hxo,Ne.symm hyz,swap₁ x o z]
      by_cases hzo : z=o
      · subst z; simp [g,boundary,hxo,hyo,swap₂ x y o,swap₁ x o y]
      have hv := vanish o ho x hx y hy z hz (Ne.symm hxo) (Ne.symm hyo) (Ne.symm hzo) hxy hxz hyz
      unfold faces at hv
      simp only [boundary,g,hxo,hyo,hzo,or_self,if_false]
      have hh : h x y z + (h o x y + h o x z + h o y z) = 0 := (by ac_rfl : _ = h x y z + h o y z + h o x z + h o x y) |>.trans hv
      exact add_right_cancel (hh.trans (double_zero _).symm)

end Erdos564PairCorrection

namespace Erdos564PairCorrection

/-- Sum of four vertices in characteristic two. -/
private def sum4 {α : Type*} [AddCommMonoid α] (v : Fin 4 → α) := v 0 + v 1 + v 2 + v 3
private def others {α : Type*} [AddCommMonoid α] (v : Fin 4 → α) : Fin 4 → α :=
  ![v 1+v 2+v 3, v 0+v 2+v 3, v 0+v 1+v 3, v 0+v 1+v 2]

-- Three-sum labels of a quadruple are the original points translated by their total.
private theorem translate_other {K : Type*} [Field K] [CharP K 2] (v : Fin 4 → K) (i : Fin 4) :
    others v i = v i + sum4 v := by
  have two : (2 : K) = 0 := CharP.cast_eq_zero K 2
  fin_cases i
  · change v 1 + v 2 + v 3 = v 0 + (v 0 + v 1 + v 2 + v 3)
    linear_combination -(v 0)*two
  · change v 0 + v 2 + v 3 = v 1 + (v 0 + v 1 + v 2 + v 3)
    linear_combination -(v 1)*two
  · change v 0 + v 1 + v 3 = v 2 + (v 0 + v 1 + v 2 + v 3)
    linear_combination -(v 2)*two
  · change v 0 + v 1 + v 2 = v 3 + (v 0 + v 1 + v 2 + v 3)
    linear_combination -(v 3)*two

/-- Suppose distinct unordered pairs in a vertex set have distinct sums. Then
parity tests for two different tetrahedra use different four-element sets of
arguments of the unary phase. Represent both quadruples by distinct entries. -/
theorem four_labels_injective {K : Type*} [Field K] [CharP K 2] {S : Set K}
    (sidon : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
      a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) (u v : Fin 4 → K)
    (hu : Function.Injective u) (hv : Function.Injective v) (us : ∀ i, u i ∈ S) (vs : ∀ i, v i ∈ S)
    (h : ∀ i, others u i = others v i) : ∀ i, u i = v i := by
  have two : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have sums (i j : Fin 4) : u i + u j = v i + v j := by
    have hi := h i; have hj := h j
    rw [translate_other,translate_other] at hi hj
    linear_combination hi + hj - (sum4 u - sum4 v)*two
  intro i
  by_contra hne
  have exchange (j : Fin 4) (hj : j ≠ i) : u i = v j := by
    rcases sidon _ (us i) _ (us j) _ (vs i) _ (vs j) (hu.ne hj.symm) (hv.ne hj.symm) (sums i j) with h | h
    · exact False.elim (hne h.1)
    · exact h.1
  fin_cases i
  · exact (show (1 : Fin 4) ≠ 2 by decide) (hv ((exchange 1 (by decide)).symm.trans (exchange 2 (by decide))))
  · exact (show (0 : Fin 4) ≠ 2 by decide) (hv ((exchange 0 (by decide)).symm.trans (exchange 2 (by decide))))
  · exact (show (0 : Fin 4) ≠ 1 by decide) (hv ((exchange 0 (by decide)).symm.trans (exchange 1 (by decide))))
  · exact (show (0 : Fin 4) ≠ 1 by decide) (hv ((exchange 0 (by decide)).symm.trans (exchange 1 (by decide))))
end Erdos564PairCorrection
