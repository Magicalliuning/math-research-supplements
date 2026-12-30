import PhaseWord
import PhaseTable

namespace HalfRuns
namespace Phase

def Off (q : ℕ) : Prop := ¬3 ∣ q ∧ 2≤q%13 ∧ q%13≤11

def Admits (P : List ℕ) (b n : ℕ) : Prop :=
  ∀ d e : ℕ, d*e=n → ¬3 ∣ e → (b*sign e*d)%13 ∈ P

theorem to_base {d : ℕ} (h : OK d) : d%13 ∈ base := by
  simpa [base,OK] using h

theorem step_member {q : ℕ} (hq : Off q) : (sign q*q)%13 ∈ steps := by
  obtain ⟨_,hl,hu⟩ := hq
  rw [Nat.mul_mod (sign q) q 13]
  unfold sign
  generalize he : q%13=z at hl hu ⊢
  split <;> interval_cases z <;> decide

theorem sign_mul {a b : ℕ} (ha : ¬3 ∣ a) (hb : ¬3 ∣ b) :
    sign (a*b) ≡ sign a*sign b [MOD 13] := by
  unfold sign
  rw [Nat.mul_mod a b 3]
  rcases (show a%3=1 ∨ a%3=2 by omega) with h|h <;>
    rcases (show b%3=1 ∨ b%3=2 by omega) with k|k <;> rw [h,k] <;> decide

theorem Admits.drop {P : List ℕ} {b n q : ℕ} (h : Admits P b (q*n)) (hq : Off q) :
    Admits (shrink P (sign q*q%13)) (b*sign q) n := by
  intro d e he h3
  have hk : ¬3 ∣ q*e := fun hh => ((by decide : Nat.Prime 3).dvd_mul.mp hh).elim hq.1 h3
  have h1 := h d (q*e) (by rw [← he];ring) hk
  have h2 := h (q*d) e (by rw [← he];ring) h3
  have h3' : sign q*sign q ≡ 1 [MOD 13] := by unfold sign;split <;> decide
  have he1 : b*sign (q*e)*d ≡ b*sign q*sign e*d [MOD 13] := by
    rw [mul_assoc b (sign q) (sign e)]
    exact ((sign_mul hq.1 h3).mul_left b).mul_right d
  have he2 : sign q*q*(b*sign q*sign e*d) ≡ b*sign e*(q*d) [MOD 13] := by
    rw [show sign q*q*(b*sign q*sign e*d)=(sign q*sign q)*(b*sign e*(q*d)) by ring]
    simpa using h3'.mul_right (b*sign e*(q*d))
  unfold Nat.ModEq at he1 he2
  rw [he1] at h1
  rw [shrink,List.mem_filter,decide_eq_true_eq]
  refine ⟨h1,?_⟩
  rw [← Nat.mul_mod,he2]
  exact h2

/-- The four entries need not be prime or distinct. -/
theorem no_product {n q r s t : ℕ} (h : Admits base 1 n)
    (hq : Off q) (hr : Off r) (hs : Off s) (ht : Off t) :
    ¬ q*r*s*t ∣ n := by
  rintro ⟨m,hm⟩
  rw [show n=q*(r*(s*(t*m))) by rw [hm];ring] at h
  have h1 := (((h.drop hq).drop hr).drop hs).drop ht
  have h2 := closed_step (closed_step (closed_step (closed_step close_four
    (step_member hq)) (step_member hr)) (step_member hs)) (step_member ht)
  rw [closed,List.isEmpty_iff] at h2
  rw [h2] at h1
  have := h1 m 1 (by simp) (by decide)
  exact List.not_mem_nil this

end Phase
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Phase.to_base
#print axioms HalfRuns.Phase.step_member
#print axioms HalfRuns.Phase.sign_mul
#print axioms HalfRuns.Phase.Admits.drop
#print axioms HalfRuns.Phase.no_product
