import Mathlib.Tactic

namespace Erdos564CollisionLinks
open Finset
open scoped Classical

/-- After fixing one good pair of probes, a common value and the ordered
    rows determine every label of the root. -/
theorem anchor_count {ι X A : Type} [Fintype ι] [Fintype X] [Fintype A]
    [Nonempty ι] [DecidableEq A] (f : X → A ≃ A) (i₀ : ι)
    (S : Finset (ι → X × A))
    (h : ∀ p ∈ S, ∀ i, f (p i).1 (p i).2 = f (p i₀).1 (p i₀).2) :
    S.card ≤ Fintype.card A * Fintype.card X ^ Fintype.card ι := by
  let enc (p : ι → X × A) : A × (ι → X) :=
    (f (p i₀).1 (p i₀).2, fun i => (p i).1)
  have hi : Set.InjOn enc (S : Set (ι → X × A)) := by
    intro p hp q hq he
    have hx : (fun i => (p i).1) = (fun i => (q i).1) := congrArg Prod.snd he
    have he' : f (p i₀).1 (p i₀).2 = f (q i₀).1 (q i₀).2 := congrArg Prod.fst he
    funext i
    have heq : (p i).1 = (q i).1 := congrFun hx i
    apply Prod.ext heq
    apply (f (p i).1).injective
    rw [h p hp i, he', ← h q hq i, heq]
  rw [← card_image_of_injOn hi]
  simpa only [Fintype.card_prod, Fintype.card_fun] using
    (card_le_univ (S.image enc))

/-- Squared influences from a uniform pointwise estimate and their
    combined first moment. -/
theorem influence_bound {α : Type*} (S : Finset α) (v : α → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hp : ∀ i ∈ S, 0 ≤ v i)
    (hv : ∀ i ∈ S, v i ≤ a) (hb : ∑ i ∈ S, v i ≤ b) :
    ∑ i ∈ S, v i ^ 2 ≤ a * b := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hb ha)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hv i hi) (hp i hi)

/-- Margins at both cutoffs in the number of shared faces. -/
theorem separation (C L : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L) :
    let q := 100*(C+L+20)
    let B := C+L+10
    let B₀ := 2*q/3-4*B
    let B₁ := 2*q/3-3*B
    3*q/5 < B₀ ∧ B₀ < B₁ ∧ B₁ < q ∧
      1/2 + (C+L+4-11*q)/3 + q/2 < -1 ∧
      1/2 + (C+L+4-q)/3 + B₁/2 < -1 := by
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem probe_margins :
    (3:ℚ)*(1-3/128) > 5/2 ∧ (11:ℚ)^2/12^2 < 125/128 ∧
      (3:ℚ)/128/6 < 1/96 ∧ (2:ℚ)-6/128 > 6/5 ∧ (6:ℚ)/5 > 1+3/128 := by
  norm_num

#print axioms anchor_count
#print axioms influence_bound
#print axioms separation
#print axioms probe_margins
end Erdos564CollisionLinks
