import FlowerStep
import Mathlib.Data.Finset.Powerset

/-! Gladkov's strong FKG inequality for uniform product bits, proved here
from scratch by splitting one coordinate. Each upper event is a core plus
any choice of pairwise disjoint labeled petals. -/
noncomputable section
open Finset
open scoped Classical
namespace CubeFlower

variable {E ι : Type*} [Fintype ι]

def mass (t : Finset E) (P : Finset E → Prop) : ℚ :=
  ∑ x ∈ t.powerset, if P x then 1 else 0

lemma mass_count (t : Finset E) (P : Finset E → Prop) :
    mass t P = (t.powerset.filter P).card := by
  unfold mass
  exact sum_boole P _

lemma mass_split (t : Finset E) {e : E} (he : e ∉ t) (P : Finset E → Prop) :
    mass (insert e t) P = mass t P + mass t (fun x => P (insert e x)) := by
  have hd : Disjoint t.powerset (t.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨z, _, rfl⟩ := mem_image.mp hy
    exact he (mem_powerset.mp hx (mem_insert_self _ _))
  have hi : Set.InjOn (insert e) (↑t.powerset : Set (Finset E)) := by
    intro x hx y hy h
    have hx' : e ∉ x := fun he' => he (mem_powerset.mp hx he')
    have hy' : e ∉ y := fun he' => he (mem_powerset.mp hy he')
    have H := congrArg (fun s : Finset E => s.erase e) h
    simpa [hx', hy'] using H
  unfold mass
  rw [powerset_insert, sum_union hd, sum_image hi]

def petal (A U : Finset E → Prop) (f : Finset E → ι) (i : ι) (x : Finset E) :=
  ¬A x ∧ U x ∧ f x = i

def above (A U : Finset E → Prop) (f : Finset E → ι) (s : Finset ι) (x : Finset E) :=
  A x ∨ (U x ∧ f x ∈ s)

omit [Fintype ι] in
lemma upper_mass (t : Finset E) (A U : Finset E → Prop) (f : Finset E → ι) (s : Finset ι) :
    mass t (above A U f s) = mass t A + ∑ i ∈ s, mass t (petal A U f i) := by
  unfold mass
  rw [sum_comm (s := s), ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases ha : A x
  · simp [above, petal, ha]
  by_cases hu : U x
  · simp [above, petal, ha, hu]
  · simp [above, petal, ha, hu]

theorem strong (t : Finset E) (A U : Finset E → Prop) (f : Finset E → ι)
    (m : ∀ s : Finset ι, Monotone (above A U f s)) :
    Good (2^t.card) (mass t A) (fun i => mass t (petal A U f i)) := by
  induction t using Finset.induction_on generalizing A U f with
  | empty =>
    have hempty (P : Finset E → Prop) : mass ∅ P = (if P ∅ then 1 else 0) := by
      unfold mass
      rw [powerset_empty, sum_singleton]
    by_cases ha : A ∅
    · norm_num [Good, hempty, petal, ha]
    by_cases hu : U ∅
    · simp [Good, hempty, petal, ha, hu, ite_pow]
    · simp [Good, hempty, petal, ha, hu]
  | @insert e t he ih =>
    let B := fun x => A (insert e x)
    let V := fun x => U (insert e x)
    let g := fun x => f (insert e x)
    have m' : ∀ s : Finset ι, Monotone (above B V g s) :=
      fun s _ _ h => m s (insert_subset_insert e h)
    have hle (s : Finset ι) :
        mass t A + ∑ i ∈ s, mass t (petal A U f i) ≤
        mass t B + ∑ i ∈ s, mass t (petal B V g i) := by
      rw [← upper_mass, ← upper_mass]
      apply sum_le_sum
      intro x _
      have h : above A U f s x → above B V g s x := m s (subset_insert e x)
      split_ifs <;> first | exact le_rfl | exact zero_le_one | contradiction | tauto
    rw [card_insert_of_notMem he, pow_succ', mass_split t he A]
    simp_rw [mass_split t he (petal A U f _)]
    exact combine _ _ _ _ _ (ih A U f m) (ih B V g m') hle

#print axioms strong
end CubeFlower
