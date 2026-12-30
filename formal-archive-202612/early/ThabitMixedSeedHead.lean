import ThabitDensityEscape
import ThabitThirdResidueClass

/-! The small seed divisors occupy 12620 residue classes modulo 15180. -/
namespace ThabitMixedSeedHead
open Finset
open ThabitClassCount (Hit headHit)
open ThabitPrimeSieve (third)

def head (n : ℕ) : Prop := headHit n ∨ 3 ∣ n
instance (n : ℕ) : Decidable (head n) := by unfold head; infer_instance

private theorem reduce {m d n : ℕ} (dv : d ∣ 15180) : Hit m d n ↔ Hit m d (n%15180) := by
  have h := (Nat.mod_modEq n 15180).of_dvd dv
  have two := h.mul_left 2
  exact or_congr ⟨fun x => h.trans x,fun x => h.symm.trans x⟩ (or_congr
    ⟨fun x => h.trans x,fun x => h.symm.trans x⟩ ⟨fun x => two.trans x,fun x => two.symm.trans x⟩)

set_option maxRecDepth 100000 in
theorem count (X : ℕ) : ((range X).filter head).card ≤ (X/15180+1)*12620 := by
  let R := (range 15180).filter head
  have size : R.card=12620 := by decide +kernel
  have eq (n : ℕ) : head n ↔ n%15180∈R := by
    simp only [R,mem_filter,mem_range,Nat.mod_lt _ (by decide : 0 < 15180),true_and,head,headHit]
    apply or_congr (or_congr (reduce (by decide)) (or_congr (reduce (by decide)) (or_congr (reduce (by decide)) (reduce (by decide)))))
    have h := (Nat.mod_modEq n 15180).of_dvd (by decide : 3 ∣ 15180)
    exact (h.dvd_iff (dvd_refl 3)).symm
  have seteq : (range X).filter head = (range X).filter fun n => n%15180∈R := by
    ext n; simp only [mem_filter,eq n]
  rw [seteq,←size]; exact ThabitClassCount.card_residue_set _ _ _

theorem of_linear {m n : ℕ} (hit : ThabitSieveCount.DivisorHit m n) (small : m < 6) : head n := by
  left
  have h := ThabitSieveCount.residue_hit hit
  have pos := hit.1
  change Hit m (orderOf (2 : ZMod (ThabitNumber.thabitNumber m))) n at h
  rw [ThabitSieveFrequencies.order_eq_table m pos (by omega)] at h
  unfold headHit
  interval_cases m
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · change Hit 5 36 n at h
    rcases h with h|h|h
    · exact Or.inl (Or.inl ((h.of_dvd (by decide : 4 ∣ 36)).trans (by decide)))
    · exact Or.inl (Or.inr (Or.inl ((h.of_dvd (by decide : 4 ∣ 36)).trans (by decide))))
    · have z := h.of_dvd (by decide : 2 ∣ 36); change (2*n)%2=11%2 at z; omega

theorem of_seven {n : ℕ} (hn : 0 < n) (hit : 7 ∣ third n) : head n := by
  right
  have c := (ThabitThirdResidueClass.exact_class (d:=7) (m:=3) (t:=3) (by decide) hn
    (by decide) (ThabitThirdResidueClass.order_of_test (by decide +kernel)) (by decide)).mp hit
  exact Nat.modEq_zero_iff_dvd.mp (c.trans (by decide))

theorem of_first {n : ℕ} (hn : 0 < n) (hit : third 1 ∣ third n) : head n := by
  have c := (ThabitThirdResidueClass.exact_class (d:=third 1) (m:=1) (t:=4) (by decide) hn
    (dvd_refl _) (ThabitThirdResidueClass.order_of_test (by decide +kernel)) (by decide)).mp hit
  exact Or.inl (Or.inl (Or.inl c))

theorem of_third {n : ℕ} (hn : 0 < n) (hit : third 3 ∣ third n) : head n :=
  of_seven hn ((by decide : 7 ∣ third 3).trans hit)

#print axioms count
#print axioms of_linear
#print axioms of_seven
#print axioms of_first
#print axioms of_third
end ThabitMixedSeedHead
