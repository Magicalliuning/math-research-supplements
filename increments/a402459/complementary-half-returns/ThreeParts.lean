import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# A signed gap for low ternary repetitions in the shifted square root
Liuning Peng (@Magicalliuning), with OpenAI Codex. OEIS A402459, partial result.
-/
namespace TernaryGap

def Clean (n z : ℕ) : Prop := ∀ i < n, z / 3^i % 3 ≤ 1

theorem Clean.tail {n z s k : ℕ} (h : Clean n z) (hs : s+k ≤ n) :
    Clean k (z/3^s) := by
  intro i hi
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact h _ (by omega)

theorem Clean.low {n z k : ℕ} (h : Clean n z) (hk : k ≤ n) :
    Clean k (z%3^k) := by
  intro i hi
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show i+1≤k by omega)
  rw [show k=i+(1+b) by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show 3 ∣ 3^(1+b) by rw [pow_add,pow_one]; exact dvd_mul_right _ _)]
  exact h _ (by omega)

theorem Clean.drop {n z : ℕ} (h : Clean (n+1) z) : Clean n (z/3) := by
  simpa using h.tail (s:=1) (k:=n) (by omega)

theorem Clean.digit {n z : ℕ} (h : Clean (n+1) z) : z%3 ≤ 1 := by
  simpa using h 0 (by omega)

def Block (n z : ℕ) : Prop := Clean n z ∧ z < 3^n

theorem Block.drop {n z : ℕ} (h : Block (n+1) z) : Block n (z/3) := by
  have hh := h.2
  rw [pow_succ] at hh
  exact ⟨h.1.drop,by omega⟩

theorem Block.half {n z : ℕ} (h : Block n z) : 2*z < 3^n := by
  induction n generalizing z with
  | zero => have := h.2; omega
  | succ n ih =>
    have := h.1.digit
    have := ih h.drop
    rw [pow_succ]
    omega

theorem Block.equal {n a b c : ℕ} (ha : Block n a) (hb : Block n b) (hc : Block n c)
    (he : a+c=2*b) : a=b ∧ b=c := by
  induction n generalizing a b c with
  | zero => have := ha.2; have := hb.2; have := hc.2; omega
  | succ n ih =>
    have := ha.1.digit
    have := hb.1.digit
    have := hc.1.digit
    have := ih ha.drop hb.drop hc.drop (by omega)
    omega

theorem Block.flip {n a b c : ℕ} (ha : Block n a) (hb : Block n b) (hc : Block n c)
    (he : a+c+2*b+1=3^n) : a=c ∧ 2*(a+b)+1=3^n := by
  induction n generalizing a b c with
  | zero => have := ha.2; have := hb.2; have := hc.2; omega
  | succ n ih =>
    have := ha.1.digit
    have := hb.1.digit
    have := hc.1.digit
    rw [pow_succ] at he ⊢
    have := ih ha.drop hb.drop hc.drop (by omega)
    omega

theorem three_parts {t Z : ℕ} (h : Clean (3*t) Z) :
    ∃ A B C q : ℕ, Block t A ∧ Block t B ∧ Block t C ∧
      Z = A + 3^t*B + (3^t)^2*C + (3^t)^3*q := by
  let T := 3^t
  have hp : 0<T := by unfold T; positivity
  refine ⟨Z%T,Z/T%T,Z/T/T%T,Z/T/T/T,
    ⟨h.low (by omega),Nat.mod_lt _ hp⟩,
    ⟨(h.tail (s:=t) (k:=t) (by omega)).low le_rfl,Nat.mod_lt _ hp⟩,
    ⟨((h.tail (s:=t) (k:=2*t) (by omega)).tail (s:=t) (k:=t)
      (by omega)).low le_rfl,Nat.mod_lt _ hp⟩,?_⟩
  change Z = Z%T+T*(Z/T%T)+T^2*(Z/T/T%T)+T^3*(Z/T/T/T)
  symm
  linear_combination Nat.mod_add_div Z T + T*(Nat.mod_add_div (Z/T) T) +
    T^2*(Nat.mod_add_div (Z/T/T) T)

theorem minus_bound {A B C T K z : ℤ} (ht : 3 ≤ T)
    (ha : 0≤A ∧ 2*A<T) (hb : 0≤B ∧ 2*B<T) (hc : 0≤C ∧ 2*C<T)
    (hap : A+C=2*B → A=B)
    (h : K=9*(A+T*(B-2*A)+T^2*(A+C-2*B+T*z)))
    (hk : 0<K) (hu : 2*K ≤ 3*(T-1)^2) : False := by
  let c := A+C-2*B+T*z
  change K=9*(A+T*(B-2*A)+T^2*c) at h
  have h0 : 0 ≤ c := by
    by_contra! hn
    linarith only [h,hk,ha.1,ha.2,hb.2,ht,
      mul_le_mul_of_nonneg_left (show c≤ -1 by omega) (sq_nonneg T),
      mul_le_mul_of_nonneg_left (show B-2*A≤B by omega) (by omega : 0≤T),
      mul_le_mul_of_nonneg_left (show 2*B≤T-1 by omega) (by omega : 0≤T),sq_nonneg T]
  have h1 : c ≤ 1 := by
    by_contra! hn
    nlinarith only [h,hu,ha.1,ht,
      mul_le_mul_of_nonneg_left (show 2≤c by omega) (sq_nonneg T),
      mul_le_mul_of_nonneg_left (show -T≤B-2*A by omega) (by omega : 0≤T),sq_nonneg T]
  rcases (by omega : c=0 ∨ c=1) with he|he
  · have hz : z=0 := by
      unfold c at he
      by_contra! hn
      rcases (by omega : z≤ -1 ∨ 1≤z) with hr|hr <;>
        nlinarith [mul_le_mul_of_nonneg_left hr (by omega : 0≤T)]
    have heq := hap (by unfold c at he; rw [hz] at he; omega)
    rw [he,heq] at h
    nlinarith [hb.1]
  · have h2 : 4*B-8*A ≥ -3*T+1 := by
      have hz : 0 ≤ z := by
        by_contra! hh
        have := mul_le_mul_of_nonneg_left (show z≤ -1 by omega) (by omega : 0≤T)
        unfold c at he
        omega
      by_cases hzero : z=0
      · unfold c at he
        rw [hzero] at he
        omega
      have := mul_le_mul_of_nonneg_left (show 1≤z by omega) (by omega : 0≤T)
      unfold c at he
      omega
    rw [he] at h
    nlinarith only [h,hu,ha.1,ht,mul_le_mul_of_nonneg_left h2
      (by omega : 0≤T),sq_nonneg T]


theorem plus_bound {A B C T K z : ℤ} (ht : 3 ≤ T)
    (ha : 0≤A ∧ 2*A<T) (hb : 0≤B ∧ 2*B<T) (hc : 0≤C ∧ 2*C<T)
    (hap : A+C+2*B+1=T → 2*(A+B)+1=T)
    (h : K=9*(A+T*(B+2*A)+T^2*(A+C+2*B+T*z)))
    (hk : 0<K) (hu : 2*K ≤ 3*(T+1)^2) : False := by
  let c := A+C+2*B+T*z
  change K=9*(A+T*(B+2*A)+T^2*c) at h
  have h0 : -1 ≤ c := by
    by_contra! hn
    nlinarith only [h,hk,ha.2,ht,
      mul_le_mul_of_nonneg_left (show c≤ -2 by omega) (sq_nonneg T),
      mul_le_mul_of_nonneg_left (show 2*(B+2*A)≤3*T-3 by omega) (by omega : 0≤T),
      sq_nonneg T]
  have h1 : c ≤ 0 := by
    by_contra! hn
    nlinarith only [h,hu,ha.1,ht,
      mul_le_mul_of_nonneg_left (show 1≤c by omega) (sq_nonneg T),
      mul_nonneg (by omega : 0≤T) (by omega : 0≤B+2*A)]
  rcases (by omega : c=0 ∨ c= -1) with he|he
  · rw [he] at h
    by_cases hz : 0 ≤ z
    · have := mul_nonneg (by omega : 0≤T) hz
      unfold c at he
      have hz1 : A=0 := by omega
      have hz2 : B=0 := by omega
      rw [hz1,hz2] at h
      linarith
    have hf := mul_le_mul_of_nonneg_left (show z≤ -1 by omega) (by omega : 0≤T)
    unfold c at he
    have hs : T+1 ≤ 4*(B+2*A) := by omega
    nlinarith only [hu,h,ha.1,ht,mul_le_mul_of_nonneg_left hs (by omega : 0≤T)]
  · rw [he] at h
    have hz : z = -1 := by
      unfold c at he
      by_contra! hn
      rcases (by omega : z≤ -2 ∨ 0≤z) with hr|hr <;>
        have := mul_le_mul_of_nonneg_left hr (by omega : 0≤T) <;> omega
    unfold c at he
    rw [hz] at he
    have hh := hap (by omega)
    linarith only [h,hk,ha.2,ht,
      mul_le_mul_of_nonneg_left (show B+2*A≤T-1 by omega) (by omega : 0≤T)]

theorem block_bound {t Z : ℕ} (ht : 0<t) (h : Clean (3*t) Z)
    {D K q : ℤ} (hd : D=(3:ℤ)^t-1 ∨ D=(3:ℤ)^t+1)
    (hk : 0<K) (hu : 2*K ≤ 3*D^2)
    (he : 9*D^2*Z = K + 9*((3:ℤ)^t)^3*q) : False := by
  obtain ⟨A,B,C,Q,ha,hb,hc,hz⟩ := three_parts h
  have ht' : (3:ℤ) ≤ 3^t := by
    exact_mod_cast (show (3:ℕ) ≤ 3^t by simpa using Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) ht)
  have ha' : 0≤(A:ℤ) ∧ 2*(A:ℤ)<3^t := ⟨by omega,by exact_mod_cast ha.half⟩
  have hb' : 0≤(B:ℤ) ∧ 2*(B:ℤ)<3^t := ⟨by omega,by exact_mod_cast hb.half⟩
  have hc' : 0≤(C:ℤ) ∧ 2*(C:ℤ)<3^t := ⟨by omega,by exact_mod_cast hc.half⟩
  rw [hz] at he
  push_cast at he
  rcases hd with rfl|rfl
  · apply minus_bound (z:=B-2*(C:ℤ)+3^t*C+((3:ℤ)^t-1)^2*Q-q) ht' ha' hb' hc' _ _ hk hu
    · intro hh
      exact_mod_cast (Block.equal ha hb hc (by omega)).1
    · linear_combination -he
  · apply plus_bound (z:=B+2*(C:ℤ)+3^t*C+((3:ℤ)^t+1)^2*Q-q) ht' ha' hb' hc' _ _ hk hu
    · intro hh
      have hm := (Block.flip ha hb hc (by exact_mod_cast hh)).2
      exact_mod_cast hm
    · linear_combination -he

end TernaryGap
