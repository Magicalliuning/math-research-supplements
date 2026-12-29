import Absorb
import Mathlib.Data.Finset.Card

/-!
# Counting estimates at a new base

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The power-scale growth predicate is taken from A301743, PR 385781.
-/

namespace Sum301
open scoped Classical

noncomputable def below (G : ℕ → Prop) (X : ℕ) :=
  (Finset.range X).filter G

theorem bounded_base {G : ℕ → Prop} (bad : ¬ FullGrowth G) :
    ∃ b : ℕ, 1 < b ∧ ∀ t : ℕ, (below G (b^t)).card ≤ (b-1)^t := by
  unfold FullGrowth at bad
  push Not at bad
  obtain ⟨b,hb,h⟩ := bad
  refine ⟨b,hb,fun t => ?_⟩
  obtain ⟨S,hS,hs⟩ := h t
  apply le_trans _ hs
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,hg⟩ := Finset.mem_filter.mp hx
  exact hS _ (Finset.mem_range.mp hx) hg

/-- The first power of b reaching X is smaller than b*X when X>1. -/
theorem round_up {b X : ℕ} (hb : 1 < b) (hx : 1 < X) :
    ∃ m, X ≤ b^m ∧ b^m < b*X := by
  have ex : ∃ m, X ≤ b^m := ⟨X,(Nat.lt_pow_self hb).le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  have sp := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he,pow_zero] at sp;omega
  | succ n =>
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left
      (lt_of_not_ge (Nat.find_min ex (show n < Nat.find ex by omega))) (by omega)

/-- Loss of one letter at b yields any fixed improvement factor
at all sufficiently large other bases and all positive powers. -/
theorem dilute {G : ℕ → Prop} (bad : ¬ FullGrowth G) (L : ℕ) (hL : 0 < L) :
    ∃ K : ℕ, ∀ D ≥ K, ∀ j : ℕ, 0 < j →
      L*(below G (D^j)).card ≤ (D-1)^j := by
  obtain ⟨b,hb,hg⟩ := bounded_base bad
  let u := b-1
  have hu : 0 < u := by unfold u;omega
  let r := 2*(b*L)
  have hr : 0 < r := by unfold r;positivity
  let K := b^(u*r)
  have hK : 1 < K := Nat.one_lt_pow (Nat.mul_pos hu hr).ne' hb
  refine ⟨K,?_⟩
  intro D hD j hj
  have hd : 1 < D := hK.trans_le hD
  obtain ⟨m,hm,hm'⟩ := round_up hb (Nat.one_lt_pow hj.ne' hd)
  have he : u*(r*j) ≤ m := by
    apply (Nat.pow_le_pow_iff_right hb).mp
    rw [← Nat.mul_assoc, pow_mul]
    exact (Nat.pow_le_pow_left hD j).trans hm
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le he
  have boost : 2^(r*j) * u^m ≤ b^m := by
    rw [hz, pow_add u, pow_add b, ←Nat.mul_assoc, pow_mul u, pow_mul b, ←mul_pow]
    have hu1 : u+1=b := by unfold u;omega
    have one := double_step u hu
    rw [hu1] at one
    exact Nat.mul_le_mul (Nat.pow_le_pow_left one _) (Nat.pow_le_pow_left (by unfold u;omega) _)
  have factor : 2^j*(b*L) ≤ 2^(r*j) := by
    have a : b*L ≤ (b*L)^j := Nat.le_self_pow hj.ne' _
    refine (Nat.mul_le_mul_left _ a).trans ?_
    rw [←mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1<2) (n:=r)).le j
  have bound : (below G (D^j)).card ≤ u^m := by
    refine (Finset.card_le_card ?_).trans (hg m)
    intro x hx
    obtain ⟨h,hg'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h).trans_le hm),hg'⟩
  have scale : D^j ≤ 2^j*(D-1)^j := by
    rw [←mul_pow]; exact Nat.pow_le_pow_left (by omega) j
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b*2^j by positivity)
  calc
    _ = (2^j*(b*L))*(below G (D^j)).card := by ring
    _ ≤ 2^(r*j)*u^m := Nat.mul_le_mul factor bound
    _ ≤ b^m := boost
    _ ≤ b*D^j := hm'.le
    _ ≤ b*(2^j*(D-1)^j) := Nat.mul_le_mul_left _ scale
    _ = _ := by rw [Nat.mul_assoc]

end Sum301
