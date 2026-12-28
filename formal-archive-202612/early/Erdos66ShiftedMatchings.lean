import Mathlib

namespace Erdos66ShiftedMatchings

open Finset

/-- The state is the input carry. Both output carries are summed at the last digit. -/
def paths {α : Type*} [Fintype α] : List (α → α → ℝ) → α → ℝ
  | [], _ => 1
  | w :: ws, x => ∑ y, w x y * paths ws y

/-- Transfer unsigned upper and lower row sums through all carry states. -/
theorem path_bounds {α : Type*} [Fintype α] (ws : List (α → α → ℝ))
    (l u : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (weights : ∀ w ∈ ws, ∀ x y, 0 ≤ w x y)
    (rows : ∀ w ∈ ws, ∀ x, l ≤ ∑ y, w x y ∧ (∑ y, w x y) ≤ u) (x : α) :
    l^ws.length ≤ paths ws x ∧ paths ws x ≤ u^ws.length := by
  induction ws generalizing x with
  | nil => simp [paths]
  | cons w ws ih =>
    have iw := fun z ↦ ih (fun f hf ↦ weights f (List.mem_cons_of_mem _ hf))
      (fun f hf ↦ rows f (List.mem_cons_of_mem _ hf)) z
    have nw := weights w (List.mem_cons_self ..) x
    obtain ⟨lo,hi⟩ := rows w (List.mem_cons_self ..) x
    simp only [List.length_cons, paths, pow_succ']
    constructor
    · calc
        _ ≤ (∑ y, w x y)*l^ws.length := mul_le_mul_of_nonneg_right lo (pow_nonneg hl _)
        _ = _ := by rw [sum_mul]
        _ ≤ _ := sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (iw y).1 (nw y))
    · calc
        _ ≤ ∑ y, w x y * u^ws.length := sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (iw y).2 (nw y))
        _ = (∑ y, w x y)*u^ws.length := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hi (pow_nonneg hu _)

/-- Expose any digit after the parent digits on both sides have been chosen. -/
theorem adaptive_fibres {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (l u : ℕ)
    (hf : ∀ a ∈ s, l ≤ (f a).card ∧ (f a).card ≤ u) :
    s.card*l ≤ (s.sigma f).card ∧ (s.sigma f).card ≤ s.card*u := by
  rw [card_sigma]
  constructor
  · simpa using (sum_le_sum (s := s) (fun a ha ↦ (hf a ha).1))
  · simpa using (sum_le_sum (s := s) (fun a ha ↦ (hf a ha).2))

/-- A digit with its incoming carry has exactly two possible integer sums. -/
theorem branch_lengths {R v : ℕ} (hv : v < R) (inc : Bool) :
    let c := inc.toNat
    (v+1-c) + (R-(v+1-c)) = R ∧
    ((range R).filter (fun x ↦ x+c ≤ v)).card = v+1-c := by
  dsimp only
  have bound : v+1-inc.toNat ≤ R := by omega
  refine ⟨by omega,?_⟩
  have eq : ((range R).filter (fun x ↦ x+inc.toNat ≤ v)) = range (v+1-inc.toNat) := by
    ext x
    simp only [mem_filter,mem_range]
    cases inc <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [eq,card_range]

/-- A common denominator centre cannot change the anti-diagonal character factor. -/
theorem denominator_sum {F : Type*} [CommRing F] (a b i j m : F) (h : i+j=m) :
    (a+i)+(b+j)=a+b+m := by rw [← h]; ring

/-- Moving one unit along a label fibre leaves all its bipartite edge sums fixed. -/
theorem move_labels {G : Type*} [AddCommGroup G] (x y h : G) :
    (x+h)+(y-h)=x+y := by abel

/-- A connected bipartite component has one free colour after the
edge sums are specified.  Equality propagates across each edge. -/
theorem labels_from_root {V G : Type*} [AddCommGroup G]
    (E : V → V → Prop) (r : V) (connected : ∀ v, Relation.ReflTransGen E r v)
    (a b : V → G) (root : a r = b r)
    (edges : ∀ v w, E v w → a v+a w=b v+b w) : a=b := by
  funext v
  induction connected v with
  | refl => exact root
  | tail walk e ih =>
    have h := edges _ _ e
    rw [ih] at h
    exact add_left_cancel h

/-- A bad local label pair affects only its share of all independent
old/new colour assignments. -/
theorem defect_sum {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (D : Finset B) (q : ℕ)
    (cap : ∀ b ∈ D, (univ.filter fun x ↦ f x=b).card ≤ q) :
    (univ.filter fun x ↦ f x ∈ D).card ≤ D.card*q := by
  classical
  let S := (univ : Finset A).filter fun x ↦ f x ∈ D
  change S.card ≤ _
  calc
    S.card = ∑ b ∈ D, (S.filter fun x ↦ f x=b).card :=
      card_eq_sum_card_fiberwise (fun x hx ↦ (mem_filter.mp hx).2)
    _ ≤ ∑ _b ∈ D, q := sum_le_sum (fun b hb ↦ (card_le_card
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)).trans (cap b hb))
    _ = _ := by simp

end Erdos66ShiftedMatchings

#print axioms Erdos66ShiftedMatchings.path_bounds
#print axioms Erdos66ShiftedMatchings.adaptive_fibres
#print axioms Erdos66ShiftedMatchings.branch_lengths
#print axioms Erdos66ShiftedMatchings.denominator_sum
#print axioms Erdos66ShiftedMatchings.move_labels
#print axioms Erdos66ShiftedMatchings.labels_from_root
#print axioms Erdos66ShiftedMatchings.defect_sum
