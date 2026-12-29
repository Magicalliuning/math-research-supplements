import Arrival
import TraceCheck
/-!
# Checking the first 96 arrival records by kernel computation

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure Suffix303
namespace Trace303

def arrival96 := data ++ [114, 44, 116, 92, 93, 117, 84, 35, 140, 118, 94, 25, 64, 150, 121, 45, 160, 1110]

set_option maxHeartbeats 5000000 in
theorem auth96 : terms 96 = arrival96 :=
  authentic (k:=0) (xs:=arrival96) (by change replay [] arrival96 = true;decide +kernel)

def flag (l : List ℕ) (i : ℕ) : Bool :=
  let x := l.getD i 0
  let b := 10^(Nat.log 10 x)
  decide (0 < x%b) && (List.range i).all (fun j =>
    let y := l.getD j 0
    decide (y < x → y%b ≠ x%b))

theorem flag_iff {l : List ℕ} {N i : ℕ} (auth : terms N = l) (lt : i < N) :
    flag l i = true ↔ Record i := by
  have atI (j : ℕ) (hj : j < N) : l.getD j 0 = a (j+1) := by
    rw [←auth]
    simpa using terms_getD_eq_a (n:=j+1) (N:=N) (by omega) (by omega)
  have p : 0 < a (i+1) := (step i).1.1
  let x := a (i+1)
  have low : 10^(Nat.log 10 x) ≤ x := Nat.pow_log_le_self _ p.ne'
  have up : x < 10^(Nat.log 10 x+1) := Nat.lt_pow_succ_log_self (by decide) _
  simp only [flag,atI i lt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Record,Waiting]
  constructor
  · rintro ⟨h,b⟩
    refine ⟨_,low,up,h,?_⟩
    intro j hj
    simpa only [atI _ (hj.trans lt)] using b j hj
  · rintro ⟨d,dl,du,nz,miss⟩
    have e := stuck_width dl du low up
    subst d
    refine ⟨nz,?_⟩
    intro j hj
    rw [atI j (by omega)]
    exact miss j hj

set_option maxHeartbeats 2000000 in
theorem flag_list : ((List.range 96).filter (flag arrival96)) = [5,76] := by decide +kernel

theorem first_records (i : ℕ) (lt : i < 96) : Record i ↔ i = 5 ∨ i = 76 := by
  have h := congrArg (fun s : List ℕ => i ∈ s) flag_list
  simp only [List.mem_filter,List.mem_range,lt,true_and,List.mem_cons,List.not_mem_nil,
    or_false,flag_iff auth96 lt] at h
  exact Iff.of_eq h

theorem repaired :
    a 6 = 210 ∧ a 7 = 10 ∧ a 77 = 125 ∧ a 90 = 25 ∧
    ¬ Waiting 7 210 ∧ ¬ Waiting 90 125 := by
  have value (i : ℕ) (lt : i < 96) : a (i+1) = arrival96.getD i 0 := by
    rw [←auth96]
    simpa using (terms_getD_eq_a (n:=i+1) (N:=96) (by omega) (by omega)).symm
  have a6 : a 6 = 210 := by rw [value 5 (by decide)];decide +kernel
  have a7 : a 7 = 10 := by rw [value 6 (by decide)];decide +kernel
  have a77 : a 77 = 125 := by rw [value 76 (by decide)];decide +kernel
  have a90 : a 90 = 25 := by rw [value 89 (by decide)];decide +kernel
  refine ⟨a6,a7,a77,a90,?_,?_⟩
  · rintro ⟨d,lo,hi,_,miss⟩
    have e := stuck_width lo hi (by decide : 10^2 ≤ 210) (by decide)
    subst d
    exact miss 6 (by decide) (by change a 7 < _;rw [a7];decide)
      (by change a 7 % _ = _;rw [a7];decide)
  · rintro ⟨d,lo,hi,_,miss⟩
    have e := stuck_width lo hi (by decide : 10^2 ≤ 125) (by decide)
    subst d
    exact miss 89 (by decide) (by change a 90 < _;rw [a90];decide)
      (by change a 90 % _ = _;rw [a90];decide)
end Trace303
#print axioms Trace303.first_records
#print axioms Trace303.repaired
