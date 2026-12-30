import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole

/- Deterministic core of the arbitrary two-row completion obstruction.
   The probabilistic existence of systems satisfying the premises is on paper. -/
namespace Erdos564GlobalCoupling

open Finset
variable {V : Type*} [DecidableEq V]

def Mono (f : Finset V → Bool) (A : Finset V) (c : Bool) : Prop :=
  ∀ e ⊆ A, e.card = 3 → f e = c

def Link (f : Finset V → Bool) (A : Finset V) (y : V) (c : Bool) : Prop :=
  ∀ e ⊆ A, e.card = 2 → f (insert y e) = c

/-- All four types of triples in a union, including the two mixed types. -/
theorem glue {f : Finset V → Bool} {A Z : Finset V} {c : Bool}
    (ha : Mono f A c) (hz : Mono f Z c)
    (hl : ∀ y ∈ Z, Link f A y c) (hr : ∀ x ∈ A, Link f Z x c) :
    Mono f (A ∪ Z) c := by
  intro e he he3
  have hA : e ∩ A ⊆ A := inter_subset_right
  have hZ : e \ A ⊆ Z := by
    intro x hx
    obtain ⟨hx', hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (he hx')).resolve_left hn
  have hd := card_sdiff_add_card_inter e A
  have hu := sdiff_union_inter e A
  rcases show (e \ A).card = 0 ∨ (e \ A).card = 1 ∨
      (e ∩ A).card = 1 ∨ (e ∩ A).card = 0 by omega with h | h | h | h
  · rw [card_eq_zero.mp h, empty_union] at hu
    exact ha e (hu ▸ hA) he3
  · obtain ⟨y, hy⟩ := card_eq_one.mp h
    have hyZ : y ∈ Z := hZ (by rw [hy]; exact mem_singleton_self y)
    rw [hy, singleton_union] at hu
    rw [← hu]
    exact hl y hyZ _ hA (by omega)
  · obtain ⟨x, hx⟩ := card_eq_one.mp h
    have hxA : x ∈ A := hA (by rw [hx]; exact mem_singleton_self x)
    rw [hx, union_singleton] at hu
    rw [← hu]
    exact hr x hxA _ hZ (by omega)
  · rw [card_eq_zero.mp h, union_empty] at hu
    exact hz e (hu ▸ hZ) he3

/-- The list is chosen before any of the external link graphs. -/
def Inner (f : Finset V → Bool) (D : Finset V)
    (P : Finset (Finset V × Bool)) (t : ℕ) : Prop :=
  ∀ g : Finset V → Bool, ∃ p ∈ P, p.1 ⊆ D ∧ p.1.card = t ∧
    Mono f p.1 p.2 ∧ ∀ e ⊆ p.1, e.card = 2 → g e = p.2

/-- On any sufficiently large subfamily of outside representatives,
    both colors have a simultaneous extension for all of D. -/
def Outer (f : Finset V → Bool) (D Y : Finset V) (b u : ℕ) : Prop :=
  ∀ c (T : Finset V), T ⊆ Y → b ≤ T.card →
    ∃ Z ⊆ T, Z.card = u ∧ Mono f Z c ∧ ∀ x ∈ D, Link f Z x c

theorem coupled_clique {f : Finset V → Bool} {D Y : Finset V}
    {P : Finset (Finset V × Bool)} {t b u : ℕ}
    (hd : Disjoint D Y) (hi : Inner f D P t) (ho : Outer f D Y b u)
    (hsize : P.card * b < Y.card) :
    ∃ c W, W ⊆ D ∪ Y ∧ W.card = t + u ∧ Mono f W c := by
  classical
  have hit (y : V) : ∃ p ∈ P, p.1 ⊆ D ∧ p.1.card = t ∧
      Mono f p.1 p.2 ∧ Link f p.1 y p.2 :=
    hi (fun e => f (insert y e))
  choose pick hp hD ht hm hlink using hit
  obtain ⟨p, _, hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Y) (t := P) (f := pick) (fun y _ => hp y) hsize
  let T := Y.filter fun y => pick y = p
  have hsub : T ⊆ Y := filter_subset _ _
  have hT : b < T.card := hbig
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < T.card by omega)
  have eq : pick y = p := (mem_filter.mp hy).2
  obtain ⟨Z, hz, hu, hmono, hzlink⟩ := ho p.2 T hsub hT.le
  have hpd : p.1 ⊆ D := eq ▸ hD y
  have hpt : p.1.card = t := eq ▸ ht y
  have hpm : Mono f p.1 p.2 := eq ▸ hm y
  have hzy := hz.trans hsub
  have hdis : Disjoint p.1 Z := (hd.mono_left hpd).mono_right hzy
  refine ⟨p.2, p.1 ∪ Z, union_subset_union hpd hzy, ?_, ?_⟩
  · rw [card_union_of_disjoint hdis, hpt, hu]
  · apply glue hpm hmono
    · intro z h
      have hz' : pick z = p := (mem_filter.mp (hz h)).2
      exact hz' ▸ hlink z
    · exact fun x hx => hzlink x (hpd hx)

/-- Convex interpolation for the Janson overlap exponent. -/
noncomputable def exponent (a j : ℝ) := a*j + j*(j-1)*(j-2)/6

theorem overlap_endpoint {a j r : ℝ} (h3 : 3 ≤ j) (hr : j ≤ r) :
    exponent a j ≤ max (exponent a 3) (exponent a r) := by
  rcases hr.eq_or_lt with h | h
  · rw [h]; exact le_max_right _ _
  have hch : (r-3) * exponent a j ≤
      (r-j) * exponent a 3 + (j-3) * exponent a r := by
    have aux : 0 ≤ (r-j)*(j-3)*(r-3)*(r+j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith)) (by linarith)
    unfold exponent
    linarith only [aux]
  have hmax := le_max_left (exponent a 3) (exponent a r)
  have hmax' := le_max_right (exponent a 3) (exponent a r)
  apply le_of_mul_le_mul_left _ (show 0 < r - 3 by linarith)
  linarith only [hch, mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hmax' (sub_nonneg.mpr h3)]

theorem outer_slack (t : ℝ) :
    (100*t)^2/6 - 9*t^2 - (199*t/2)^2/6 = 61*t^2/8 := by ring

/-- Tangent-free chord estimate for the outer linked overlap sum. -/
noncomputable def linked (a j : ℝ) := a*j + (j+1)*j*(j-1)/6

theorem linked_decay {a j r : ℝ} (hj : 3 ≤ j) (hr : j ≤ r)
    (hs : linked a r ≤ linked a 3 - (r-3)) :
    linked a j ≤ linked a 3 - (j-3) := by
  rcases hr.eq_or_lt with h | h
  · rwa [h]
  have aux : 0 ≤ (r-j)*(j-3)*(r-3)*(r+j+3) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < r-3 by linarith)
  have hmul := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hj)
  unfold linked at *
  linarith only [hmul, aux]

/-- Margin after flooring the core exponent, with a variable gain t/2.
    l includes the four levels reserved in the first-moment estimate. -/
theorem variable_slack {k l t : ℝ} (ht : 100 ≤ t) (hk : 100*t ≤ k)
    (hl : 100*l ≤ t) :
    k*t/16 ≤ (k-l)^2/6 - 1 - 9*t^2 - (k-t/2)^2/6 := by
  have ht' : 0 ≤ t := by linarith
  have hk' : 0 ≤ k := by linarith
  nlinarith only [sq_nonneg l, mul_le_mul_of_nonneg_right hk ht',
    mul_le_mul_of_nonneg_left hl hk', mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 100) ht]

/-- Expected number of spoiled inner triples and normalized outer masks,
    after bounding Q by 2^(t^2) and writing x = 2^(-t^2). -/
theorem edit_budget {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) :
    16*x^11 + 192*x^15 + 64*x^11 < 1/2 := by
  have a := pow_le_pow_left₀ hx h 11
  have b := pow_le_pow_left₀ hx h 15
  linarith only [a, b]

#print axioms glue
#print axioms coupled_clique
#print axioms overlap_endpoint
#print axioms outer_slack
#print axioms linked_decay
#print axioms variable_slack
#print axioms edit_budget
end Erdos564GlobalCoupling
