import TenPairs

/-!
# The finite sparse case for ten forward shifts

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
The growth factor 31/10 is below the square root of ten. Every loss
up to the final cutoff is charged against the same final pair count.
-/

namespace Sum301.TenPairs
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy
open Sum301.StuckTransfer Sum301.PrefixDensityClosure
open scoped Classical

theorem a_max (a : ℕ → ℕ) (j : ℕ) : A a j ≤ 10^j :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem h_max (a : ℕ → ℕ) (j : ℕ) : H a j ≤ 10^j :=
  (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- Both recurrences are propagated at factor 31/10. For the
prefix estimate one has 10(135+9·30) ≤ 31·135. For the hit estimate
one has 100(135+5·30) ≤ 31²·30. -/
theorem envelope {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (m n : ℕ) (low : pairs a n < 10*10^m) :
    ∀ r : ℕ, m+r ≤ n →
      10^r * (A a (m+r) + 2*pairs a n + 113) ≤ 135 * 31^r * 10^m ∧
      10^r * (H a (m+r) + 1) ≤ 30 * 31^r * 10^m := by
  let B := fun j => A a j + 2*pairs a n + 113
  let G := fun j => H a j + 1
  have b (j) : B (j+1) ≤ B j + 9*G j := by
    have h := step ha j
    unfold B G
    omega
  have g (j : ℕ) (hj : j+2 ≤ n) : G (j+2) ≤ B j + 5*G j := by
    have h := two_steps ha hj
    unfold B G
    omega
  have pos : 0 < 10^m := by positivity
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    cases r with
    | zero =>
      have x := a_max a m
      have y := h_max a m
      simp only [pow_zero,Nat.add_zero,one_mul,mul_one]
      constructor <;> omega
    | succ r =>
      have up := ih r (by omega) (by omega)
      change 10^r*B (m+r) ≤ 135*31^r*10^m ∧ 10^r*G (m+r) ≤ 30*31^r*10^m at up
      constructor
      · change 10^(r+1)*B (m+(r+1)) ≤ 135*31^(r+1)*10^m
        rw [←Nat.add_assoc m r 1]
        calc
          _ ≤ 10^(r+1)*(B (m+r)+9*G (m+r)) := Nat.mul_le_mul_left _ (b _)
          _ = 10*(10^r*B (m+r))+90*(10^r*G (m+r)) := by ring
          _ ≤ 10*(135*31^r*10^m)+90*(30*31^r*10^m) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ up.1) (Nat.mul_le_mul_left _ up.2)
          _ ≤ 135*31^(r+1)*10^m := by
            rw [pow_succ 31]
            nlinarith only [Nat.zero_le (31^r*10^m)]
      · cases r with
        | zero =>
          have x := h_max a (m+1)
          rw [pow_succ'] at x
          norm_num
          omega
        | succ r =>
          have prev := ih r (by omega) (by omega)
          change 10^r*B (m+r) ≤ 135*31^r*10^m ∧ 10^r*G (m+r) ≤ 30*31^r*10^m at prev
          change 10^(r+2)*G (m+(r+2)) ≤ 30*31^(r+2)*10^m
          rw [←Nat.add_assoc m r 2]
          calc
            _ ≤ 10^(r+2)*(B (m+r)+5*G (m+r)) := Nat.mul_le_mul_left _ (g _ (by omega))
            _ = 100*(10^r*B (m+r))+500*(10^r*G (m+r)) := by ring
            _ ≤ 100*(135*31^r*10^m)+500*(30*31^r*10^m) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ prev.1) (Nat.mul_le_mul_left _ prev.2)
            _ ≤ 30*31^(r+2)*10^m := by
              rw [pow_add 31 r 2]
              nlinarith only [Nat.zero_le (31^r*10^m)]

theorem small_power (r : ℕ) (h : 1000^r ≤ 9900*961^r) : r < 240 := by
  by_contra! big
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le big
  have strict : 9900*961^240 < (1000:ℕ)^240 := by decide
  have a := Nat.mul_lt_mul_of_pos_right strict (by positivity : 0 < 961^t)
  have b := Nat.mul_le_mul_left (1000^240) (Nat.pow_le_pow_left (by decide : 961≤1000) t)
  rw [ht,pow_add 1000 240,pow_add 961 240,←Nat.mul_assoc 9900] at h
  exact (a.trans_le b).not_ge h

/-- A single cutoff below the loose threshold 11 cannot have arbitrarily
low density. The very small absolute constant is used only to make the
eventual contradiction uniform. -/
theorem density_from_pairs {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (hn : 0 < n) (cost : 10^n*pairs a n ≤ 11*(H a n)^2) :
    10^n ≤ 10^121 * H a n := by
  let C := pairs a n
  have cp : 0 < C := one_pair ha hn
  let X := 10^n
  have base : X ≤ 10^239*C := by
    by_cases large : X ≤ C
    · exact large.trans (Nat.le_mul_of_pos_left _ (by positivity))
    let m := Nat.log 10 C
    have h : 10^m ≤ C ∧ C < 10^(m+1) :=
      (Nat.log_eq_iff (.inr ⟨by decide,cp.ne'⟩)).mp rfl
    have mn : m ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp
      (h.1.trans (lt_of_not_ge large).le)
    let r := n-m
    have eq : n=m+r := by unfold r;omega
    have g : 10^r * H a n ≤ 30 * 31^r * 10^m := by
      have low : pairs a n < 10*10^m := by have h2 := h.2;rw [pow_succ'] at h2;exact h2
      have f := (envelope ha m n low r eq.ge).2
      rw [←eq] at f
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) f
    have t : 1000^r ≤ 9900*961^r := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (10^m)^2)
      calc
        1000^r*(10^m)^2 = (10^r)^2*(X*10^m) := by
          have xe : X = 10^m*10^r := by unfold X;rw [eq,pow_add]
          have power : (1000:ℕ)^r = (10^r)^3 := by
            rw [show (1000:ℕ)=10^3 by decide,←pow_mul,Nat.mul_comm 3 r,pow_mul]
          rw [xe,power]
          ring
        _ ≤ (10^r)^2*(11*(H a n)^2) := Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left X h.1).trans cost)
        _ = 11*(10^r*H a n)^2 := by ring
        _ ≤ 11*(30*31^r*10^m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 2)
        _ = 9900*961^r*(10^m)^2 := by
          have e : (961:ℕ)^r = (31^r)^2 := by
            rw [show (961:ℕ)=31^2 by decide,←pow_mul,Nat.mul_comm 2 r,pow_mul]
          rw [e]
          ring
    have rr : r ≤ 239 := by have := small_power r t;omega
    have ex : X = 10^r*10^m := by unfold X;rw [eq,Nat.add_comm,pow_add]
    rw [ex]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) rr) h.1
  have sq : X^2 ≤ (10^121*H a n)^2 := by
    calc
      X^2 = X*X := by ring
      _ ≤ X*(10^239*C) := Nat.mul_le_mul_left X base
      _ = 10^239*(X*C) := by ring
      _ ≤ 10^239*(11*(H a n)^2) := Nat.mul_le_mul_left _ cost
      _ ≤ (10^121*H a n)^2 := by
        rw [mul_pow,←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
  by_contra! too
  exact (Nat.pow_lt_pow_left too (by decide : (2:ℕ) ≠ 0)).not_ge sq

end Sum301.TenPairs
