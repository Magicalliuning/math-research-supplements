import ThabitTransferClasses
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! Five proper divisors of third entries above exponent 26285321. Each row is
(seed exponent, divisor, exact period). The odd-period divisor also occurs in
both linear entries, and the four even-period divisors occur only in the third. -/
namespace ThabitPositive35A
open ThabitPrimeSieve (third)
open ThabitNumber (thabitNumber)
open ThabitIntervalSieve (Triple)

def rows : List (ℕ × ℕ × ℕ) := [
  (26347696,17473744753,364036349), (27275896,18153599041,1134599940),
  (27440239,17783219089,2222902386), (27935728,17361853697,4340463424),
  (31447000,17788023809,4447005952)]

private def test (row : ℕ × ℕ × ℕ) :=
  let (m,d,t) := row
  ThabitThirdWideFactor.test 26 35 (m,d) && ThabitThirdResidueClass.orderTest d t &&
    decide (0 < m ∧ 0 < t)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 10000000 in
private theorem checked : rows.all test=true := by decide +kernel

private theorem prime17473744753 : Nat.Prime 17473744753 := by
  apply lucas_primality _ (5 : ZMod 17473744753)
  · change (5:ZMod 17473744753)^17473744752=1; reduce_mod_char
  · intro q hp dvd
    have mem := (Nat.mem_primeFactorsList (by decide : (17473744752:ℕ)≠0)).mpr ⟨hp,dvd⟩
    rw [show (17473744752:ℕ).primeFactorsList=[2, 2, 2, 2, 3, 61, 5967809] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime18153599041 : Nat.Prime 18153599041 := by
  apply lucas_primality _ (19 : ZMod 18153599041)
  · change (19:ZMod 18153599041)^18153599040=1; reduce_mod_char
  · intro q hp dvd
    have mem := (Nat.mem_primeFactorsList (by decide : (18153599040:ℕ)≠0)).mpr ⟨hp,dvd⟩
    rw [show (18153599040:ℕ).primeFactorsList=[2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 2101111] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime17783219089 : Nat.Prime 17783219089 := by
  apply lucas_primality _ (7 : ZMod 17783219089)
  · change (7:ZMod 17783219089)^17783219088=1; reduce_mod_char
  · intro q hp dvd
    have mem := (Nat.mem_primeFactorsList (by decide : (17783219088:ℕ)≠0)).mpr ⟨hp,dvd⟩
    rw [show (17783219088:ℕ).primeFactorsList=[2, 2, 2, 2, 3, 3, 3, 2389, 17231] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime17361853697 : Nat.Prime 17361853697 := by
  apply lucas_primality _ (3 : ZMod 17361853697)
  · change (3:ZMod 17361853697)^17361853696=1; reduce_mod_char
  · intro q hp dvd
    have mem := (Nat.mem_primeFactorsList (by decide : (17361853696:ℕ)≠0)).mpr ⟨hp,dvd⟩
    rw [show (17361853696:ℕ).primeFactorsList=[2, 2, 2, 2, 2, 2, 2, 2, 11, 6165431] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at mem
    rcases mem with rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime17788023809 : Nat.Prime 17788023809 := by
  apply lucas_primality _ (3 : ZMod 17788023809)
  · change (3:ZMod 17788023809)^17788023808=1; reduce_mod_char
  · intro q hp dvd
    have mem := (Nat.mem_primeFactorsList (by decide : (17788023808:ℕ)≠0)).mpr ⟨hp,dvd⟩
    rw [show (17788023808:ℕ).primeFactorsList=[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17371117] by decide +kernel] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at mem
    rcases mem with rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime_at {m d t : ℕ} (mem : (m,d,t)∈rows) : d.Prime := by
  have ds : d ∈ rows.map (fun r => r.2.1) := List.mem_map.mpr ⟨_,mem,rfl⟩
  change d ∈ [17473744753, 18153599041, 17783219089, 17361853697, 17788023809] at ds
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ds
  rcases ds with rfl|rfl|rfl|rfl|rfl
  · exact prime17473744753
  · exact prime18153599041
  · exact prime17783219089
  · exact prime17361853697
  · exact prime17788023809

theorem facts {m d t : ℕ} (mem : (m,d,t)∈rows) :
    (1<d ∧ d<third m ∧ d∣third m) ∧ orderOf (4:ZMod d)=t ∧ 0 < m ∧ 0 < t ∧ d.Prime := by
  have h := List.all_eq_true.mp checked (m,d,t) mem
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨ThabitThirdWideFactor.proper h.1.1, ThabitThirdResidueClass.order_of_test h.1.2,h.2.1,h.2.2,prime_at mem⟩

#print axioms facts
end ThabitPositive35A
