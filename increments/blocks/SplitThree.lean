import Savings
/-!
A length obstruction for a positive group with at least two units.
Liuning Peng with OpenAI Codex, following @Alex-Bouchet #3265215.
-/

namespace Savings
variable {n c : ℕ} {B : Bag}

def Covers (f : ℕ) (A : Bag) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ weight A + f →
  ∃ Q R : Bag, A = Q+R ∧ weight Q < t ∧ t ≤ weight Q + f

lemma extend {A : Bag} {f p : ℕ} (h : Covers f A) (fit : p+1 ≤ weight A+f) :
    Covers f (p ::ₘ A) := by
  intro t pt le
  by_cases small : t ≤ weight A + f
  · obtain ⟨Q,R,e,q1,q2⟩ := h t pt small
    exact ⟨Q,p ::ₘ R,by rw [e,Multiset.add_cons],q1,q2⟩
  rw [weight_cons] at le
  obtain ⟨Q,R,e,q1,q2⟩ := h (t-(p+1)) (by omega) (by omega)
  exact ⟨p ::ₘ Q,R,by rw [e,Multiset.cons_add],by rw [weight_cons];omega,
    by rw [weight_cons];omega⟩

lemma cut_cost {A R : Bag} {f : ℕ} (units : 2 ≤ f)
    (total : weight A + f + weight R = c)
    (long : n < A.card + f + R.card)
    (bound : weight A + f < n)
    (stuck : ∀ p ∈ R, weight A+f ≤ p) :
    3*n ≤ c+1 := by
  let r := weight A+f
  have nonneg : 2 ≤ r := by unfold r; omega
  have high : r*R.card ≤ R.sum := by
    clear total long
    induction R using Multiset.induction_on with
    | empty => simp
    | cons p R ih =>
      have e : r ≤ p := stuck p (by simp)
      have h := ih (fun v hv => stuck v (by simp [hv]))
      rw [Multiset.sum_cons,Multiset.card_cons,Nat.mul_succ]
      omega
  have ac : A.card + f ≤ r := by unfold r weight;omega
  have size : n+1 ≤ r+R.card := by omega
  have rn : r+1 ≤ n := bound
  have w : r+R.sum+R.card = c := by unfold r;unfold weight at *;omega
  nlinarith only [Nat.mul_le_mul_left (r+1) size,high,w,
    Nat.mul_le_mul_left (r-2) rn,show r-2+2=r by omega,
    Nat.mul_le_mul_left (n-r-1) nonneg,show n-r-1+(r+1)=n by omega]

lemma greedy (A R : Bag) {f : ℕ} (units : 2 ≤ f) (h : Covers f A)
    (total : weight A + f + weight R = c) (long : n < A.card+f+R.card)
    (cn : c+1 < 3*n) :
    ∀ t, 1 ≤ t → t ≤ n → ∃ Q U : Bag,
      A+R = Q+U ∧ weight Q < t ∧ t ≤ weight Q+f := by
  induction R using Multiset.strongInductionOn generalizing A with
  | _ R ih =>
    by_cases bound : weight A+f < n
    · have ex : ∃ p ∈ R, p+1 ≤ weight A+f := by
        by_contra! bad
        have := cut_cost units total long bound (fun p hp => by have := bad p hp;omega)
        omega
      obtain ⟨p,hp,fit⟩ := ex
      obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hp
      have w := ih U (by rw [eu];exact Multiset.lt_cons_self _ _) (p ::ₘ A) (extend h fit)
        (by rw [eu,weight_cons] at total;rw [weight_cons];omega)
        (by rw [eu,Multiset.card_cons] at long; rw [Multiset.card_cons];omega)
      rw [eu,Multiset.add_cons,← Multiset.cons_add]
      exact w
    · intro t pt tn
      obtain ⟨Q,U,e,lt,le⟩ := h t pt (by omega)
      exact ⟨Q,U+R,by rw [e,add_assoc],lt,le⟩

lemma split_three (legal : Legal c B) (bad : B.sum < c-n)
    (units : 2 ≤ c-weight B) (cn : c+1 < 3*n) {t : ℕ} (pt : 1 ≤ t) (tn : t ≤ n) :
    ∃ Q R : Bag, B = Q+R ∧ weight Q < t ∧ t ≤ weight Q + (c-weight B) := by
  have base : Covers (c-weight B) 0 := fun t ht le =>
    ⟨0,0,by simp,by simp [weight];omega,le⟩
  have cap := legal.cap
  have h := greedy 0 B units base (by simp [weight];unfold weight at cap;omega : _ = c)
    (by simp; unfold weight at *;omega : n < _) cn t pt tn
  rwa [zero_add] at h

end Savings
