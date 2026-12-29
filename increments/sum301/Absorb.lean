import Mathlib.Tactic

/-!
# Full power-scale growth is stable under linear counting losses
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Motivation: the growth hypothesis in Left to Solve PR 385781 for A301743.
-/

namespace Sum301

def FullGrowth (F : ℕ → Prop) : Prop :=
  ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
    (∀ x, x < b^k → F x → x ∈ S) → (b-1)^k < S.card

theorem bernoulli_nat (a n : ℕ) : 1 + a*n ≤ (1+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    nlinarith [Nat.zero_le (a*n*a)]

theorem double_step (u : ℕ) (hu : 0 < u) : 2 * u^u ≤ (u+1)^u := by
  have aux (n : ℕ) : (u+n) * u^n ≤ u * (u+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      have z := Nat.mul_le_mul_right (u+1) ih
      nlinarith [Nat.zero_le (n * u^n)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u by omega)
  nlinarith [aux u]

theorem choose_block (b C : ℕ) (hb : 1 < b) :
    ∃ M : ℕ, 0 < M ∧ (1+2*C*b*M)*(b-1)^M ≤ b^M-1 := by
  let u := b-1
  have hu : 0 < u := by unfold u;omega
  let q := 8*(C+1)*b*b
  let M := u*(q+q)
  have hq : 0 < q := by unfold q;positivity
  have hm : 0 < M := by unfold M;positivity
  refine ⟨M,hm,?_⟩
  have sq : q*q < 2^(q+q) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_self (by decide)) (Nat.lt_pow_self (by decide))
  have hlow : 1+2*C*b*M ≤ q*q := by
    have h1 : 1+2*C*b*(u+u) ≤ q := by
      unfold q
      have sub : u ≤ b := by unfold u;omega
      nlinarith [Nat.mul_le_mul_left (C*b) sub,Nat.zero_le (C*b*b)]
    have h2 := Nat.mul_le_mul_right q h1
    unfold M
    nlinarith
  have base : (1+2*C*b*M) * u^M < 2^(q+q) * u^M :=
    Nat.mul_lt_mul_of_pos_right (hlow.trans_lt sq) (by positivity)
  have h2 : 2^(q+q) * u^M ≤ b^M := by
    unfold M
    rw [pow_mul,pow_mul,← mul_pow]
    apply Nat.pow_le_pow_left
    have eq : b = u+1 := by unfold u;omega
    exact (double_step u hu).trans_eq (by rw [eq])
  exact Nat.le_sub_one_of_lt (base.trans_le h2)

/-- Sufficient to have a fixed linear overhead in the number of blocks.
The multiplier b also allows conversion to ordinary decimal length. -/
theorem growth_transfer {F G : ℕ → Prop} (C : ℕ)
    (cover : ∀ b : ℕ, 1 < b → ∀ k : ℕ, 0 < k → ∀ S : Finset ℕ,
      (∀ x, x < b^k → G x → x ∈ S) →
      ∃ T : Finset ℕ, (∀ x, x < b^k → F x → x ∈ T) ∧
        T.card ≤ C*b*k*(S.card+1))
    (hf : FullGrowth F) : FullGrowth G := by
  intro b hb
  obtain ⟨M,hM,hs⟩ := choose_block b C hb
  obtain ⟨j,hj⟩ := hf (b^M) (Nat.one_lt_pow hM.ne' hb)
  have hjp : 0 < j := by
    by_contra! h
    have hz : j=0 := by omega
    subst j
    have h0 := hj {0} (by intro x hx _; simp at hx; simp [show x=0 by omega])
    simp at h0
  refine ⟨M*j,?_⟩
  intro S hS
  obtain ⟨T,hT,hc⟩ := cover b hb _ (Nat.mul_pos hM hjp) S hS
  have low := hj T (by rw [←pow_mul];exact hT)
  by_contra! small
  have pos : 0 < (b-1)^(M*j) := Nat.pow_pos (by omega)
  have high := Nat.mul_le_mul_left (C*b*(M*j)) (show S.card+1 ≤ 2*(b-1)^(M*j) by omega)
  have ub := Nat.pow_le_pow_left hs j
  rw [mul_pow,←pow_mul] at ub
  have co : C*b*(M*j)*2 ≤ (1+2*C*b*M)^j := by
    refine le_trans ?_ (bernoulli_nat _ _)
    nlinarith
  rw [←Nat.mul_assoc (C*b*(M*j)) 2] at high
  exact low.not_ge (hc.trans (high.trans ((Nat.mul_le_mul_right _ co).trans ub)))

end Sum301
