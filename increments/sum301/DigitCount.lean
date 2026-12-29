import Crossings

/-!
# The total digit count cannot stay below the doubling threshold
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Sum301.ZeroOrder
open OMA.S_oeis_a301743 Crossings

theorem add_width {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (D (x+y)).length ≤ (D x).length + (D y).length := by
  let X := 10^(D x).length
  let Y := 10^(D y).length
  have px : x < X := by
    unfold X D; rw [List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp le_rfl
  have py : y < Y := by
    unfold Y D; rw [List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp le_rfl
  have two : 2 ≤ X := by omega
  have two' : 2 ≤ Y := by omega
  have xy : X+Y ≤ X*Y := by nlinarith
  change (Nat.digits 10 (x+y)).reverse.length ≤ _
  rw [List.length_reverse,Nat.digits_length_le_iff (by decide : 1<10),pow_add]
  exact lt_of_lt_of_le (Nat.add_lt_add px py) xy

theorem sum_length {a : ℕ → ℕ} (pos : ∀ i,0<a i) (i : ℕ) :
    (digitStr (sums a) i).length ≤ (digitStr a i).length + (digitStr a (i+1)).length := by
  induction i with
  | zero => simp [digitStr]
  | succ i ih =>
    have w : (D (sums a i)).length ≤ (D (a i)).length+(D (a (i+1))).length :=
      add_width (pos i) (pos (i+1))
    have e := congrArg List.length (step a i)
    rw [List.length_append] at e
    rw [step (sums a) i,step a (i+1),List.length_append,List.length_append]
    omega

theorem no_double {a : ℕ → ℕ} (inj : Function.Injective a) (B : ℕ) :
    ¬ ∀ n, (digitStr a (B+2*n)).length ≤ 2*(digitStr a (B+n)).length := by
  intro h
  let L := (digitStr a (B+1)).length
  have dyadic (k : ℕ) : (digitStr a (B+2^k)).length ≤ 2^k*L := by
    induction k with
    | zero => simp [L]
    | succ k ih =>
      rw [pow_succ',Nat.mul_assoc]
      exact (h (2^k)).trans (Nat.mul_le_mul_left 2 ih)
  obtain ⟨N,hN⟩ := late_large inj (10^(2*L))
  let n := 2^N
  have big : N < n := Nat.lt_pow_self (by decide)
  have lower (m : ℕ) : (2*L+1)*m ≤ (digitStr a (B+n+m)).length := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : 2*L < (D (a (B+n+m))).length := by
        rw [D,List.length_reverse]
        exact (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (hN _ (by omega))
      rw [Nat.mul_succ,←Nat.add_assoc (B+n) m 1,step a (B+n+m),List.length_append]
      omega
  have high := h n
  have low := lower n
  have dh : (digitStr a (B+n)).length ≤ n*L := dyadic N
  rw [Nat.add_assoc,←two_mul] at low
  nlinarith

end Sum301.ZeroOrder
