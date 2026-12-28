import ThabitMixedSeedAllCutoffs

/-! Three exceptional seed periods are coprime to 12. Only four classes modulo 12
can escape the initial sieve. Count each new class only on those four classes. -/
namespace ThabitSeedOverlap
open Finset
open ThabitClassCount (Hit)
open ThabitMixedSeedHead (head)
open ThabitPrimeSieve (third)

private def pass (n : ℕ) := n%4≠1 ∧ n%4≠2 ∧ n%3≠0
private instance (n : ℕ) : Decidable (pass n) := by unfold pass; infer_instance
private def rows (L : ℕ) (f : ℕ → Prop) [DecidablePred f] := (range L).filter fun n => pass n ∧ f n
private def pull (X L : ℕ) (r : Finset ℕ) := (range X).filter fun n => n%L∈r
private def r6 := rows 1140 (Hit 6 95)
private def r7 := rows 2292 (Hit 7 191)
private def r2 := rows 420 (fun n => n ≡ 2 [MOD 35])

private theorem pass_of {n : ℕ} (h : ¬head n) : pass n := by
  refine ⟨fun h1 => h (Or.inl (Or.inl (Or.inl h1))),fun h2 => h (Or.inl (Or.inl (Or.inr (Or.inl h2)))),?_⟩
  intro z; exact h (Or.inr (Nat.dvd_of_mod_eq_zero z))

private theorem pass_mod {L n : ℕ} (d4 : 4∣L) (d3 : 3∣L) (h : pass n) : pass (n%L) := by
  simpa only [pass,Nat.mod_mod_of_dvd _ d4,Nat.mod_mod_of_dvd _ d3] using h

private theorem hit_mod {d L m n : ℕ} (dv : d∣L) (h : Hit m d n) : Hit m d (n%L) := by
  have e := (Nat.mod_modEq n L).of_dvd dv
  exact h.imp (fun v => e.trans v) (Or.imp (fun v => e.trans v) (fun v => (e.mul_left 2).trans v))

private theorem p6 : ThabitEarlierDivisors.period 6=95 := ThabitSieveFrequencies.order_eq_table_to_35 _ (by decide) (by decide)
private theorem p7 : ThabitEarlierDivisors.period 7=191 := ThabitSieveFrequencies.order_eq_table_to_35 _ (by decide) (by decide)
private theorem p2 : ThabitThirdSeedPeriods.period 2=35 := ThabitThirdResidueClass.order_of_test (d:=third 2) (by decide +kernel)

def small (X : ℕ) := (((range X).filter head ∪ pull X 1140 r6) ∪ pull X 2292 r7) ∪ pull X 420 r2

private theorem head_mem {X n : ℕ} (lt : n<X) (h : head n) : n∈small X :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lt,h⟩)))

theorem linear_mem {X m n : ℕ} (lt : n<X) (hm : m<8) (h : ThabitSieveCount.DivisorHit m n) : n∈small X := by
  by_cases a : head n
  · exact head_mem lt a
  have lo : 6 ≤ m := by by_contra! b; exact a (ThabitMixedSeedHead.of_linear h b)
  have hit := ThabitSieveCount.residue_hit h
  have pas := pass_of a
  interval_cases m
  · rw [p6] at hit
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr lt,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),pass_mod (by decide) (by decide) pas,hit_mod (by decide) hit⟩⟩)))
  · rw [p7] at hit
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr lt,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),pass_mod (by decide) (by decide) pas,hit_mod (by decide) hit⟩⟩))

theorem third_mem {X n : ℕ} (lt : n<X) (pos : 0<n) (h : third 2∣third n) : n∈small X := by
  by_cases a : head n
  · exact head_mem lt a
  have c := (ThabitThirdSeedPeriods.class_iff (by decide : 0<2) pos).mp h
  rw [p2] at c
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr lt,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),pass_mod (by decide) (by decide) (pass_of a),((Nat.mod_modEq n 420).of_dvd (by decide : 35∣420)).trans c⟩⟩)

set_option maxRecDepth 20000 in
theorem small_card (X : ℕ) : (small X).card  ≤  (X/15180+1)*12620+(X/1140+1)*12+(X/2292+1)*12+(X/420+1)*4 := by
  have s6 := ThabitClassCount.card_residue_set X 1140 r6
  have s7 := ThabitClassCount.card_residue_set X 2292 r7
  have s2 := ThabitClassCount.card_residue_set X 420 r2
  rw [show r6.card=12 by decide +kernel] at s6
  rw [show r7.card=12 by decide +kernel] at s7
  rw [show r2.card=4 by decide +kernel] at s2
  unfold small
  calc _  ≤  _ := card_union_le _ _
       _  ≤  _ := Nat.add_le_add (card_union_le _ _) s2
       _  ≤  _ := Nat.add_le_add_right (Nat.add_le_add (card_union_le _ _) s7) _
       _  ≤  _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (ThabitMixedSeedHead.count X) s6) _) _

theorem head_mem_of {X n : ℕ} (lt : n<X) (h : head n) : n∈small X := head_mem lt h

theorem frequency_gain : (189/200:ℚ)  ≥  199/200 - 3/ThabitEarlierDivisors.period 6 - 3/ThabitEarlierDivisors.period 7 - 1/ThabitThirdSeedPeriods.period 2 + 12/1140+12/2292+4/420 := by
  rw [p6,p7,p2]; norm_num

#print axioms small_card
#print axioms frequency_gain
end ThabitSeedOverlap
