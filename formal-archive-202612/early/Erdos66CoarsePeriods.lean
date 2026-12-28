import Mathlib

namespace Erdos66CoarsePeriods

open Finset

/-- This includes the borrow at the low digit of the reflected partner. -/
theorem partner_digit {q : ℤ} (hq : 0 < q) (n a i : ℤ) :
    (n - (a + q*i)) / q = (n-a)/q-i ∧
    (n - (a + q*i)) % q = (n-a)%q := by
  rw [show n - (a + q*i) = (n-a) + (-i)*q by ring]
  constructor
  · rw [Int.add_mul_ediv_right _ _ hq.ne']
    exact (sub_eq_add_neg _ _).symm
  · exact Int.add_mul_emod_self_right (n-a) (-i) q

/-- Count a physical residue fibre including both endpoints of the cut convention. -/
theorem interval_fibre {q a : ℤ} (hq : 0 < q) (ha : 0 ≤ a) (ha' : a < q)
    (l u : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ((Ico l u).filter (fun x ↦ x % q = a ∧ P (x/q))).card =
    ((Ico ((l-1-a)/q+1) ((u-1-a)/q+1)).filter P).card := by
  have mem_iff (z i : ℤ) : z ≤ a+q*i ↔ (z-1-a)/q < i := by
    rw [Int.ediv_lt_iff_lt_mul hq, mul_comm i q]
    omega
  have rem (i : ℤ) : (a+q*i)%q = a := by simp [Int.emod_eq_of_lt ha ha']
  have quo (i : ℤ) : (a+q*i)/q = i := by simp [Int.add_mul_ediv_left, hq.ne', Int.ediv_eq_zero_of_lt ha ha']
  apply card_bij' (fun x _ ↦ x/q) (fun i _ ↦ a+q*i)
  · intro x hx
    obtain ⟨⟨hl,hu⟩,hr,hP⟩ := (show (l ≤ x ∧ x < u) ∧ x%q=a ∧ P (x/q) by simpa using hx)
    have he : x = a+q*(x/q) := by rw [← hr, Int.emod_add_mul_ediv]
    have h₁ := (mem_iff l (x/q)).mp (by rwa [← he])
    have h₂ : ¬ (u-1-a)/q < x/q := fun h ↦ (not_le.mpr hu) (he ▸ (mem_iff u (x/q)).mpr h)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hP⟩
  · intro i hi
    obtain ⟨⟨hl,hu⟩,hP⟩ := (show ((l-1-a)/q+1 ≤ i ∧ i < (u-1-a)/q+1) ∧ P i by simpa using hi)
    have h₁ := (mem_iff l i).mpr (by omega)
    have h₂ : ¬ u ≤ a+q*i := fun h ↦ (by have := (mem_iff u i).mp h; omega)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,by omega⟩,rem i,by rwa [quo]⟩
  · intro x hx
    have hr := (mem_filter.mp hx).2.1
    rw [← hr, Int.emod_add_mul_ediv]
  · intro i _
    exact quo i

/-- Restrict a physical interval successively to the low digit and the
coarse progression assigned to one congruence class of first addends. -/
theorem progression_fibre {q d a b : ℤ} (hq : 0 < q) (hd : 0 < d)
    (ha : 0 ≤ a) (haq : a < q) (hb : 0 ≤ b) (hbd : b < d)
    (l u : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ((Ico l u).filter (fun x ↦ x%q=a ∧ (x/q)%d=b ∧ P ((x/q)/d))).card =
    ((Ico (((l-1-a)/q-b)/d+1) (((u-1-a)/q-b)/d+1)).filter P).card := by
  rw [interval_fibre hq ha haq l u (fun i ↦ i%d=b ∧ P (i/d))]
  simpa using interval_fibre hd hb hbd ((l-1-a)/q+1) ((u-1-a)/q+1) P

/-- A nonzero translation preserving an occupied set of low digits must have
both a carrying and a noncarrying digit. -/
theorem both_carries (C : Finset ℕ) (hn : C.Nonempty) {q r : ℕ}
    (hr : 0 < r) (hrq : r < q) (bound : ∀ a ∈ C, a < q)
    (rot : ∀ a ∈ C, (a+r)%q ∈ C) :
    (∃ a ∈ C, a+r < q) ∧ (∃ a ∈ C, q ≤ a+r) := by
  constructor
  · let a := C.min' hn
    have ha : a ∈ C := min'_mem _ _
    refine ⟨a,ha,?_⟩
    by_contra! h
    have hb : a ≤ (a+r)%q := C.min'_le _ (rot a ha)
    have h₂ : a+r-q < q := by have := bound a ha; omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h₂] at hb
    change a ≤ a+r-q at hb
    omega
  · let a := C.max' hn
    have ha : a ∈ C := max'_mem _ _
    refine ⟨a,ha,?_⟩
    by_contra! h
    have hb : (a+r)%q ≤ a := C.le_max' _ (rot a ha)
    rw [Nat.mod_eq_of_lt h] at hb
    change a+r ≤ a at hb
    omega

/-- A point in a thick digit of the changed radix keeps its original
block number when its accumulated drift stays below the empty end cell. -/
theorem changed_radix_block (q e j u w z Δ : ℤ) (hq : 0 < q)
    (hz : 0 ≤ z) (hzw : z < w) (hu : 0 ≤ w*u)
    (he : 0 ≤ e*j) (hd : e*j ≤ Δ) (last : w*u+w+Δ ≤ q) :
    (((q+e)*j + w*u+z)/q = j) ∧
    (((q+e)*j + w*u+z)%q = w*u+(z+e*j)) ∧
    z+e*j < w+Δ := by
  have id' : (q+e)*j+w*u+z = (w*u+(z+e*j))+q*j := by ring
  have lo : 0 ≤ w*u+(z+e*j) := by omega
  have hi : w*u+(z+e*j) < q := by omega
  rw [id']
  exact ⟨by simp [Int.add_mul_ediv_left, hq.ne', Int.ediv_eq_zero_of_lt lo hi],
    by simp [Int.emod_eq_of_lt lo hi], by omega⟩

/-- The interior of each old digit survives every permitted drift. -/
theorem retained_digit (q e j u w z Δ : ℤ) (he : 0 ≤ e*j)
    (hd : e*j ≤ Δ) (lo : Δ ≤ z) (hi : z < w) :
    ∃ z' : ℤ, 0 ≤ z' ∧ z' < w ∧ q*j+w*u+z = (q+e)*j+w*u+z' := by
  exact ⟨z-e*j, by omega, by omega, by ring⟩

end Erdos66CoarsePeriods

#print axioms Erdos66CoarsePeriods.partner_digit
#print axioms Erdos66CoarsePeriods.interval_fibre
#print axioms Erdos66CoarsePeriods.both_carries

#print axioms Erdos66CoarsePeriods.progression_fibre
#print axioms Erdos66CoarsePeriods.changed_radix_block
#print axioms Erdos66CoarsePeriods.retained_digit
