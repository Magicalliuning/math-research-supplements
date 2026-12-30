import Mathlib.Tactic
namespace Erdos564External
open Finset

theorem retained {α β : Type*} [DecidableEq β] (M : Finset α) (f : α → β)
    (inj : Function.Injective f) (lost : Finset β)
    (n h : ℕ) (mass : n ≤ M.card + h) :
    n ≤ (M.filter (fun v => f v ∉ lost)).card + h + lost.card := by
  classical
  let A := M.filter (fun v => f v ∈ lost)
  have inc : A.image f ⊆ lost := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have bd := card_le_card inc
  rw [card_image_of_injective _ inj] at bd
  dsimp [A] at bd
  have eq : (M.filter (fun v => f v ∈ lost)).card +
      (M.filter (fun v => f v ∉ lost)).card = M.card :=
    card_filter_add_card_filter_not (fun v => f v ∈ lost)
  omega

theorem lost_centres (n r bad t : ℕ) (hr : 0 < r)
    (fee : bad*r ≤ 4*(t*r)) (hn : t ≤ n) : bad ≤ 4*n := by
  rw [← mul_assoc] at fee
  have := Nat.le_of_mul_le_mul_right fee hr
  omega

theorem fraction (s r selected out : ℕ) (hs : 2 ≤ s)
    (h : s-1 ≤ 2*r) (kept : 3*r ≤ 4*selected)
    (p : s-1+selected ≤ out) : 11*s ≤ 8*out+11 := by omega

theorem amplification (s r sel out : ℝ) (h : s-1 ≤ 2*r)
    (kept : 3*r ≤ 4*sel) (p : s-1+sel ≤ out) :
    (11/8)*(s-4) ≤ out-4 := by linarith

theorem both_colours (u v K J : ℝ) (hn : 0 < J) (hk : 0 < K)
    (hu : u ≤ K*J) (hv : 0 ≤ v) (ls : J^2 ≤ 144*(u*v)) :
    J/(144*K) ≤ v := by
  apply (div_le_iff₀ (by positivity : 0 < 144*K)).mpr
  apply le_of_mul_le_mul_right _ hn
  nlinarith [mul_le_mul_of_nonneg_right hu hv]

theorem final_step (a K J : ℝ) (hk : 0 < K) (hj : 1152*K < J)
    (gain : 288*K^2 < a) : K*J < 4+a*(J/(144*K)-4) := by
  have hj' : 0 < J := by linarith
  have h : J/(288*K) < J/(144*K)-4 := by
    field_simp
    linarith
  have h₀ := mul_lt_mul_of_pos_right gain (by positivity : 0 < J/(288*K))
  have eq : 288*K^2*(J/(288*K)) = K*J := by field_simp
  rw [eq] at h₀
  have ha : 0 < a := by nlinarith [sq_nonneg K]
  linarith [mul_lt_mul_of_pos_left h ha]

theorem repeated {ι : Type*} (D : ι → ι → Bool) (x y : ι) (b : Bool)
    (opposite : D x y ≠ D y x) (e : D x y = b) (e' : D y x = b) : False :=
  opposite (e.trans e'.symm)

#print axioms retained
#print axioms lost_centres
#print axioms fraction
#print axioms amplification
#print axioms both_colours
#print axioms final_step
#print axioms repeated
end Erdos564External
