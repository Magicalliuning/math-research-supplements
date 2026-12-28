import FactorPath

namespace HalfRuns
namespace Factor

def bit (a d : ℕ) : ℕ := if a=(d+1)%3 then 0 else 1

theorem bit_le (a d : ℕ) : bit a d≤1 := by unfold bit; split <;> omega

theorem bit_inj {a b d : ℕ} (ha : a<3) (hb : b<3) (hd : d<3)
    (h1 : a≠d) (h2 : b≠d) (he : bit a d=bit b d) : a=b := by
  unfold bit at he
  interval_cases d <;> split_ifs at he <;> omega

def width (v m : ℕ) : ℕ := if m=0 then 0 else 1+(m-v)

def code (v U : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 =>
    if 0<s ∧ s<v then code v U s
    else 2*code v U s + bit (U/3^s%3) (excluded v s (lowPart U s))

theorem width_step {v s : ℕ} (hv : 0<v) :
    width v (s+1) = if 0<s ∧ s<v then width v s else width v s + 1 := by
  by_cases hz : s=0
  · subst s
    rw [if_neg (by omega : ¬(0<0 ∧ 0<v))]
    unfold width
    rw [if_neg (by decide : 0+1≠0),if_pos rfl,Nat.sub_eq_zero_of_le hv]
  · unfold width
    rw [if_neg (by omega : s+1≠0),if_neg hz]
    by_cases hs : s<v
    · rw [if_pos (show 0<s ∧ s<v by omega),Nat.sub_eq_zero_of_le hs,Nat.sub_eq_zero_of_le hs.le]
    · rw [if_neg (by omega : ¬(0<s ∧ s<v))]
      omega

theorem code_lt {v : ℕ} (hv : 0<v) (U m : ℕ) : code v U m < 2^(width v m) := by
  induction m with
  | zero => simp [code,width]
  | succ s ih =>
    rw [code,width_step hv]
    by_cases h : 0<s ∧ s<v
    · rwa [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,pow_succ]
      have := bit_le (U/3^s%3) (excluded v s (lowPart U s))
      omega

theorem code_injective {v m A B : ℕ} (ha : Path v m A) (hb : Path v m B)
    (he : code v A m=code v B m) : A%3^m=B%3^m := by
  have hi : ∀ i≤m, code v A i=code v B i → A%3^i=B%3^i := by
    intro i him
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      intro hd
      rw [code,code] at hd
      have hu := ha.no_digit him
      have hw := hb.no_digit him
      have ha' := bit_le (A/3^i%3) (excluded v i (lowPart A i))
      have hb' := bit_le (B/3^i%3) (excluded v i (lowPart B i))
      have h1 : code v A i=code v B i := by split_ifs at hd <;> omega
      have h2 := ih (by omega) h1
      have h3 : lowPart A i=lowPart B i := h2
      have h4 : A/3^i%3=B/3^i%3 := by
        by_cases hh : 0<i ∧ i<v
        · rw [ha.forced hh.1 hh.2,hb.forced hh.1 hh.2,h3]
        · rw [if_neg hh,if_neg hh,h3,h1] at hd
          rw [h3] at hu
          exact bit_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
            (excluded_lt _ _ _) hu hw (by omega)
      rw [two_chunks A i 1,two_chunks B i 1,h2,block,block,pow_one,h4]
  exact hi _ le_rfl he

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.bit_le
#print axioms HalfRuns.Factor.bit_inj
#print axioms HalfRuns.Factor.width_step
#print axioms HalfRuns.Factor.code_lt
#print axioms HalfRuns.Factor.code_injective
