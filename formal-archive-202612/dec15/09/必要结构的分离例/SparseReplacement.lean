import Mathlib.Tactic

namespace Erdos564SparseReplacement
open Finset

/-- Abstract version of the third-row constraint. 'read a x y z' uses
    the label at x and the other two rows y,z. -/
structure Replaceable {X A : Type*} (read : A → X → X → X → A)
    (G : A → Set X) : Prop where
  root : ∀ a x x' y z, x ∈ G a → x' ∈ G a → y ∈ G a → z ∈ G a →
    x ≠ y → x ≠ z → x' ≠ y → x' ≠ z → y ≠ z →
    read a x y z = read a x' y z
  other : ∀ b y x x' z, y ∈ G b → x ∈ G b → x' ∈ G b →
    y ≠ z → x ≠ y → x ≠ z → x' ≠ y → x' ≠ z →
    read b y x z = read b y x' z

theorem merge_face {X A : Type*} {read : A → X → X → X → A}
    {G : A → Set X} (h : Replaceable read G) (a b c : A) (x x' y z : X)
    (ha : x ∈ G a ∧ x' ∈ G a ∧ y ∈ G a ∧ z ∈ G a)
    (hb : x ∈ G b ∧ x' ∈ G b ∧ y ∈ G b)
    (hc : x ∈ G c ∧ x' ∈ G c ∧ z ∈ G c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxy' : x' ≠ y) (hxz' : x' ≠ z)
    (hyz : y ≠ z) :
    (read a x y z, read b y x z, read c z x y) =
    (read a x' y z, read b y x' z, read c z x' y) := by
  rw [h.root a x x' y z ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 hxy hxz hxy' hxz' hyz,
    h.other b y x x' z hb.2.2 hb.1 hb.2.1 hyz hxy hxz hxy' hxz',
    h.other c z x x' y hc.2.2 hc.1 hc.2.1 hyz.symm hxz hxy hxz' hxy']

/-- Thresholding by the first moment after deleting forbidden tuples. -/
theorem find_tuple {ι : Type*} (S : Finset ι) (b : ι → Prop) [DecidablePred b]
    (v : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) (hv : ∀ i ∈ S, v i ≤ 1)
    (hs : a * S.card + (S.filter b).card < ∑ i ∈ S, v i) :
    ∃ i ∈ S, ¬b i ∧ a < v i := by
  by_contra! hn
  have h : ∑ i ∈ S, v i ≤ ∑ i ∈ S, (a + if b i then (1:ℝ) else 0) := by
    apply sum_le_sum
    intro i hi
    split_ifs with hbi
    · linarith [hv i hi]
    · simpa using hn i hi hbi
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
    nsmul_eq_mul] at h
  linarith

theorem rate (g q : ℝ) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    let e := 1 / (100 * (g+1) * (q+1))
    2*(g+1)*e < 1/4 ∧ (q+2)*(g+1)*e < 1/2 := by
  have hp : 0 < 100 * (g+1) * (q+1) := by positivity
  dsimp
  constructor <;> rw [← mul_div_assoc, div_lt_iff₀ hp] <;> nlinarith

theorem separate_tags {ι : Type*} {X : Type*} [LinearOrder ι] {Z : Type*} [AddLeftCancelMonoid Z] (t : ι → X → Z)
    (S : Set X) (i j : ι) (hi : Set.InjOn (t i) S) (hj : Set.InjOn (t j) S)
    (c : Z) : Set.InjOn (fun x => c + t (min i j) x) S := by
  intro a ha b hb he
  have he' : t (min i j) a = t (min i j) b := add_left_cancel he
  rcases le_total i j with h | h
  · rw [min_eq_left h] at he'
    exact hi ha hb he'
  · rw [min_eq_right h] at he'
    exact hj ha hb he'

#print axioms merge_face
#print axioms find_tuple
#print axioms rate
#print axioms separate_tags
end Erdos564SparseReplacement
