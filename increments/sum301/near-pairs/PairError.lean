import BoundaryCost
import TenGrowth

/-!
# Summable error of the inverse short-pair statistic

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
Scale the pair count by the square of the hit count. The reciprocal
statistic has an absolutely summable error from decimal density even
when that density tends to zero. The proof propagates one earlier loss
with geometric decay. No lower density is assumed.
-/
namespace Sum301.TenPairs
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy Sum301.PrefixDensityClosure
open Sum301.StuckTransfer
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open scoped Classical
noncomputable section

def R (a : ℕ → ℕ) (n : ℕ) := (rightDef (postSeedPref a) n).card
def spent (a : ℕ → ℕ) (n : ℕ) := 10*H a n-pairs a n + 10*R a n+10
def reserve (a : ℕ → ℕ) (n : ℕ) := budget a n+10*A a n+2

theorem a_next (a : ℕ → ℕ) (n : ℕ) : A a (n+1)+R a n ≤ 10*A a n :=
  A_succ_add_R_le _ (pref_closed a) n

theorem reserve_step {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    reserve a (n+1)+spent a n ≤ 10*reserve a n := by
  have h := a_next a n
  have t := budget_step (actual_guards ha) n
  have p := pairs_bound a n
  unfold spent reserve
  omega

theorem a_from_h {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    A a n ≤ H a n + R a n+1 := by
  have sb : noNzExt (postSeedPref a) n ⊆ rightDef (postSeedPref a) n := by
    intro x hx
    simp only [noNzExt,rightDef,Finset.mem_filter] at hx ⊢
    exact ⟨hx.1,1,by decide,hx.2 1 (by decide) (by decide)⟩
  exact (prefSet_le_termsBelow_add_noNzExt_add_one ha n).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (Finset.card_le_card sb) _) _)

theorem pairs_mono (a : ℕ → ℕ) : Monotone (pairs a) := by
  intro m n mn
  unfold pairs
  refine Finset.sum_le_sum (fun d _ => Finset.card_le_card ?_)
  intro x hx
  obtain ⟨h,g⟩ := Finset.mem_filter.mp hx
  obtain ⟨l,e⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp l).trans_le
      (Nat.pow_le_pow_right (by decide) mn)),e⟩,g⟩

/-- At the first width where the dictionary pays the final pair count,
the dictionary size is itself controlled by the current loss. -/
theorem anchor {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ}
    (pos : 0 < pairs a n) (few : 13*pairs a n < H a n) :
    ∃ m ≤ n, pairs a n ≤ A a m ∧ A a m ≤ 10*pairs a n ∧
      9*A a m ≤ spent a m := by
  have e : H a n ≤ A a n+12 := termsBelow_le_prefSet_add_seed a n
  have ex : ∃ m, pairs a n ≤ A a m := ⟨n,by omega⟩
  let m := Nat.find ex
  have mn : m ≤ n := Nat.find_min' ex (by omega)
  have base : pairs a n ≤ A a m := Nat.find_spec ex
  refine ⟨m,mn,base,?_,?_⟩
  · by_cases h : m=0
    · rw [h]
      have u := a_max a 0
      rw [pow_zero] at u
      omega
    have prev : A a (m-1)<pairs a n :=
      lt_of_not_ge (Nat.find_min ex (show m-1 < m by omega))
    have top := a_next a (m-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at top
    omega
  · have small := pairs_mono a mn
    have h := a_from_h ha m
    unfold spent
    omega

theorem anchored_envelope {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (m n : ℕ) (low : pairs a n ≤ A a m) (pos : 0 < A a m) :
    ∀ r : ℕ, m+r ≤ n →
      10^r * (A a (m+r) + 2*pairs a n + 113) ≤ 135 * 31^r * A a m ∧
      10^r * (H a (m+r) + 1) ≤ 30 * 31^r * A a m := by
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
  have base : H a m ≤ A a m+12 := termsBelow_le_prefSet_add_seed a m
  have following : H a (m+1) ≤ A a (m+1)+12 := termsBelow_le_prefSet_add_seed a (m+1)
  have next := a_next a m
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    cases r with
    | zero =>
      simp only [pow_zero,Nat.add_zero,one_mul,mul_one]
      constructor <;> omega
    | succ r =>
      have up := ih r (by omega) (by omega)
      change 10^r*B (m+r) ≤ 135*31^r*A a m ∧ 10^r*G (m+r) ≤ 30*31^r*A a m at up
      constructor
      · change 10^(r+1)*B (m+(r+1)) ≤ 135*31^(r+1)*A a m
        rw [←Nat.add_assoc m r 1]
        calc
          _ ≤ 10^(r+1)*(B (m+r)+9*G (m+r)) := Nat.mul_le_mul_left _ (b _)
          _ = 10*(10^r*B (m+r))+90*(10^r*G (m+r)) := by ring
          _ ≤ 10*(135*31^r*A a m)+90*(30*31^r*A a m) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ up.1) (Nat.mul_le_mul_left _ up.2)
          _ ≤ 135*31^(r+1)*A a m := by
            rw [pow_succ 31]
            nlinarith only [Nat.zero_le (31^r*A a m)]
      · cases r with
        | zero =>
          norm_num
          omega
        | succ r =>
          have prev := ih r (by omega) (by omega)
          change 10^r*B (m+r) ≤ 135*31^r*A a m ∧ 10^r*G (m+r) ≤ 30*31^r*A a m at prev
          change 10^(r+2)*G (m+(r+2)) ≤ 30*31^(r+2)*A a m
          rw [←Nat.add_assoc m r 2]
          calc
            _ ≤ 10^(r+2)*(B (m+r)+5*G (m+r)) := Nat.mul_le_mul_left _ (g _ (by omega))
            _ = 100*(10^r*B (m+r))+500*(10^r*G (m+r)) := by ring
            _ ≤ 100*(135*31^r*A a m)+500*(30*31^r*A a m) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ prev.1) (Nat.mul_le_mul_left _ prev.2)
            _ ≤ 30*31^(r+2)*A a m := by
              rw [pow_add 31 r 2]
              nlinarith only [Nat.zero_le (31^r*A a m)]

/-- The term count at scale n is compared to the scale that first paid
for the final pair count. Squaring 31/10 and dividing by ten gives 961/1000. -/
theorem earlier_charge {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} (pos : 0<pairs a n) (few : 13*pairs a n < H a n) :
    ∃ m r : ℕ, n=m+r ∧
      H a n*(10*H a n-pairs a n)*(1000^r*10^m) ≤
        10000*(961^r*spent a m)*(10^n*pairs a n) := by
  obtain ⟨m,mn,p,u,w⟩ := anchor ha pos few
  let r := n-m
  have eq : n=m+r := by unfold r;omega
  refine ⟨m,r,eq,?_⟩
  have e := (anchored_envelope ha m n p (pos.trans_le p) r eq.ge).2
  rw [←eq] at e
  have t : 10^r*H a n ≤ 30*31^r*A a m :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans e
  have credit : 9*(A a m)^2 ≤ 10*(spent a m*pairs a n) := by
    have f := Nat.mul_le_mul w u
    nlinarith only [f]
  have e1 : (1000:ℕ)^r*10^m = (10^r)^2*10^n := by
    have j : (1000:ℕ)^r=(10^r)^3 := by
      rw [show (1000:ℕ)=10^3 by decide,←pow_mul,Nat.mul_comm 3 r,pow_mul]
    rw [j,eq,pow_add 10 m]
    ring
  have e2 : (961:ℕ)^r=(31^r)^2 := by
    rw [show (961:ℕ)=31^2 by decide,←pow_mul,Nat.mul_comm 2 r,pow_mul]
  calc
    _ ≤ H a n*(10*H a n)*(1000^r*10^m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = 10^n*(10*(10^r*H a n)^2) := by rw [e1];ring
    _ ≤ 10^n*(10*(30*31^r*A a m)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _))
    _ = (10^n*1000*(31^r)^2)*(9*(A a m)^2) := by ring
    _ ≤ (10^n*1000*(31^r)^2)*(10*(spent a m*pairs a n)) :=
      Nat.mul_le_mul_left _ credit
    _ = _ := by rw [e2];ring

def chargeAt (a : ℕ → ℕ) (n : ℕ) : ℚ := (spent a n : ℚ)/10^n
def carryCost (a : ℕ → ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => 961/1000*carryCost a n + chargeAt a n

def gap (a : ℕ → ℕ) (n : ℕ) : ℚ :=
  ((H a n : ℚ) * ((10*H a n-pairs a n : ℕ) : ℚ))/(10^n*(pairs a n : ℚ))

theorem charge_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ chargeAt a n := by
  unfold chargeAt
  positivity

theorem carry_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ carryCost a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (mul_nonneg (by norm_num) ih) (charge_nonneg a n)

theorem carry_contains (a : ℕ → ℕ) (m r : ℕ) :
    (961/1000:ℚ)^r * chargeAt a m ≤ carryCost a (m+r+1) := by
  induction r with
  | zero =>
    rw [pow_zero,one_mul,Nat.add_zero,carryCost]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (carry_nonneg _ _))
  | succ r ih =>
    rw [pow_succ',mul_assoc,carryCost,←Nat.add_assoc m r 1]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
      (le_add_of_nonneg_right (charge_nonneg _ _))

theorem gap_point {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) :
    gap a n ≤ 10000*carryCost a (n+1) := by
  by_cases zero : pairs a n=0
  · simp only [gap,zero,Nat.cast_zero,mul_zero,div_zero]
    exact mul_nonneg (by norm_num) (carry_nonneg _ _)
  have pp : 0 < pairs a n := Nat.pos_of_ne_zero zero
  rcases le_or_gt (H a n) (13*pairs a n) with large|sparse
  · have l : H a n * (10*H a n-pairs a n) ≤ 10000*spent a n*pairs a n := by
      calc
        _ ≤ 13*pairs a n*spent a n :=
          Nat.mul_le_mul large (by unfold spent;omega)
        _ ≤ 10000*pairs a n*spent a n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ = _ := by ring
    have c := carry_contains a n 0
    rw [pow_zero,one_mul,Nat.add_zero] at c
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℚ)≤10000))
    unfold gap chargeAt
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have lq : (H a n:ℚ) * ((10*H a n-pairs a n : ℕ):ℚ) ≤
        10000*spent a n*(pairs a n:ℚ) := by exact_mod_cast l
    convert mul_le_mul_of_nonneg_right lq (by positivity : (0:ℚ)≤10^n) using 1
    ring
  obtain ⟨m,r,e,c⟩ := earlier_charge ha pp sparse
  have bound := carry_contains a m r
  rw [←e] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℚ)≤10000))
  unfold gap chargeAt
  rw [div_pow,div_mul_div_comm,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast c

theorem finite_spending {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    (∑ n ∈ Finset.range N, chargeAt a n) + 10*reserve a N/((10:ℚ)^N)
      ≤ 10*(reserve a 0:ℚ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have q : (reserve a (n+1):ℚ)+spent a n ≤ 10*(reserve a n:ℚ) := by
      exact_mod_cast reserve_step ha n
    rw [Finset.sum_range_succ,add_assoc]
    refine le_trans (add_le_add le_rfl ?_) ih
    unfold chargeAt
    rw [pow_succ]
    field_simp
    linarith only [q]

theorem finite_carry (a : ℕ → ℕ) (N : ℕ) :
    39/1000 * (∑ n ∈ Finset.range N, carryCost a (n+1)) + 961/1000*carryCost a N =
      ∑ n ∈ Finset.range N, chargeAt a n := by
  induction N with
  | zero => simp [carryCost]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,carryCost]
    linarith only [ih]

/-- Absolute summability of the excess of the inverse pair statistic
over the decimal density. In particular there is no positive-density
assumption in this conclusion. -/
theorem total_error {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∑ n ∈ Finset.range N, gap a n ≤ 600000000 := by
  have small : reserve a 0 ≤ 204 := by
    have h := budget_zero a
    have p := a_max a 0
    rw [pow_zero] at p
    unfold reserve
    omega
  have start : (reserve a 0:ℚ) ≤ 204 := by exact_mod_cast small
  have h := finite_spending ha N
  have x := finite_carry a N
  have z := carry_nonneg a N
  have y : (0:ℚ) ≤ 10*reserve a N/((10:ℚ)^N) := by positivity
  have b := Finset.sum_le_sum (s:=Finset.range N) (fun n _ => gap_point ha n)
  rw [←Finset.mul_sum] at b
  linarith only [h,x,z,y,b,start]

theorem gap_eq {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} (hn : 0<n) :
    gap a n = 10*(H a n:ℚ)^2/((10:ℚ)^n*(pairs a n:ℚ)) - (H a n:ℚ)/10^n := by
  have pos := one_pair ha hn
  unfold gap
  rw [Nat.cast_sub (pairs_bound a n)]
  push_cast
  field_simp

end
end Sum301.TenPairs
