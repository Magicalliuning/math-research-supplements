import Mathlib.Tactic

/-! Finite averaging when the output record decides which coordinate
is to be left free. The path spaces can have different cardinalities. -/
namespace PathReservoir
open Finset Fintype Function

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P : I → Type*} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

private def exchange (P : I → Type*) (i : I) :
    ((∀ a, P a) × P i) ≃ ((∀ a, P a) × P i) :=
  let swap := fun z : (∀ a, P a) × P i => (update z.1 i z.2, z.1 i)
  have inv : Involutive swap := by
    rintro ⟨p,z⟩
    simp [swap,update_idem]
  ⟨swap,swap,inv,inv⟩

theorem leave_free (record : (∀ a, P a) → L) (center : L → I) :
    ∃ r : L, ∃ p : ∀ a, P a,
      Fintype.card (P (center r)) ≤ Fintype.card L *
        (univ.filter (fun z : P (center r) => record (update p (center r) z) = r)).card := by
  classical
  let Ω := ∀ a, P a
  have : Nonempty L := ⟨record (Classical.arbitrary Ω)⟩
  let N := fun r => (univ.filter (fun p : Ω => record p = r)).card
  have cnt : ∑ r, N r = Fintype.card Ω := by
    unfold N
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le (s := univ)
    (f := fun _ : L => Fintype.card Ω)
    (g := fun r => Fintype.card L * N r) univ_nonempty
    (by rw [← Finset.mul_sum,cnt]; simp)
  let i := center r
  let Y := fun p : Ω => univ.filter (fun z : P i => record (update p i z) = r)
  have eq : ∑ p, (Y p).card = N r * Fintype.card (P i) := by
    let w := fun z : Ω × P i => if record z.1 = r then (1 : ℕ) else 0
    calc
      _ = ∑ z : Ω × P i, w (exchange P i z) := by
        rw [Fintype.sum_prod_type]
        simp [Y,w,exchange]
      _ = ∑ z : Ω × P i, w z := Equiv.sum_comp (exchange P i) w
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [w,N,mul_comm]
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le (s := univ)
    (f := fun _ : Ω => Fintype.card (P i))
    (g := fun p => Fintype.card L * (Y p).card) univ_nonempty (by
      rw [← Finset.mul_sum,eq,sum_const,card_univ,smul_eq_mul,← mul_assoc]
      exact Nat.mul_le_mul_right _ hr)
  exact ⟨r,p,hp⟩

#print axioms leave_free

end PathReservoir
