import Ends

namespace Words6

notation "R8" => Fin 8

def dropPair (r : R8) : L6 × L6 :=
  match r.val with
  | 0 => (0,0)
  | 1 => (1,1)
  | 2 => (2,3)
  | 3 => (2,4)
  | 4 => (2,5)
  | 5 => (3,4)
  | 6 => (3,5)
  | _ => (4,5)

def edge (x : L6) (r : R8) : Prop := x ≠ (dropPair r).1 ∧ x ≠ (dropPair r).2
instance (x : L6) (r : R8) : Decidable (edge x r) := by unfold edge; infer_instance

theorem triples8 : Triple edge := by unfold Triple; decide +kernel

theorem common8 : ∀ r s : R8, ∃ i, edge i r ∧ edge i s := by decide +kernel

def Demand (x y : L6) : Prop :=
  (x = y ∧ (x = 0 ∨ x = 1)) ∨
  (x ≠ y ∧ x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1)

instance (x y : L6) : Decidable (Demand x y) := by unfold Demand; infer_instance

theorem demand8 : ∀ x y, Demand x y → ∃ r : R8, ∀ z, edge z r ↔ z ≠ x ∧ z ≠ y := by
  decide +kernel

theorem partners : ∀ x, Demand x x ∨ ∃ y z w,
    Demand x y ∧ Demand x z ∧ Demand x w ∧
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by decide +kernel

def prev (i : I3) : I3 := if i = 0 then 2 else if i = 1 then 0 else 1
def Good (u v s t : Slot) : Prop :=
  (s = t ∧ (s = u ∨ s = v)) ∨ (s ≠ t ∧ s ≠ u ∧ s ≠ v ∧ t ≠ u ∧ t ≠ v)
instance (u v s t : Slot) : Decidable (Good u v s t) := by unfold Good; infer_instance

set_option maxHeartbeats 1000000 in
theorem allocation : ∀ u v : Slot, u ≠ v → ∃ a b c d : I3,
    Good u v (true,a) (true,b) ∧ Good u v (false,c) (false,d) ∧
    ∀ k, k = a ∨ k = b ∨ prev k = c ∨ prev k = d := by
  rintro ⟨p,i⟩ ⟨q,j⟩
  revert p i q j
  decide +kernel

theorem pullGood (f : L6 ≃ Slot) (s t : Slot)
    (h : Good (f 0) (f 1) s t) : Demand (f.symm s) (f.symm t) := by
  unfold Demand
  simp only [ne_eq, Equiv.symm_apply_eq,
    f.symm.injective.eq_iff]
  exact h
end Words6
