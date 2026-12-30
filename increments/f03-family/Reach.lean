import Pair
import Mathlib.Tactic.Linarith

namespace F03
variable {m : ℕ} {a : ℕ → ℕ}

/-- At reset the prospective endpoint is too small to be a composite
    with least prime divisor greater than the entire reset height. -/
theorem restart_safe (hm : 1 ≤ m) (ha : Orbit m a)
    {z n g y : ℕ} (last : Previous m a z n g y) (hz : a z = 0)
    (bad : ¬(clock m z).Prime) : 0 < a n := by
  have hn := last.index
  have hzn := last.distance
  have hy := last.height
  rw [hz, zero_add] at hy
  have hz2 : 1 < clock m z := lt_of_lt_of_le (by omega) (clock_ge hm z)
  have hf := last.wait_lt (Nat.minFac_prime (ne_of_gt hz2)).one_lt
    (show (clock m z).minFac ∣ clock m (z + a z) by rw [hz,add_zero]; exact Nat.minFac_dvd _)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < clock m z) bad
  have sq : (y+1)^2 ≤ clock m z := le_trans (Nat.pow_le_pow_left hf 2) hs
  by_contra! h
  have eq : clock m n = y := (restart ha (by omega) (by omega : a n = 0)).symm.trans hy
  have hy1 : m ≤ y := by
    rw [← eq]
    have hle := Nat.mul_le_mul_left m (by omega : 1 ≤ n)
    unfold clock
    omega
  rw [hzn, Nat.add_assoc, clock_add, eq] at sq
  nlinarith [Nat.mul_le_mul_right (1+y) hy1]

/-- Both incoming events are part of the actual sequence. Here d is the
    preceding event size (or reset value), g the last nonunit subtraction,
    and y the length of the final unit run, possibly zero. -/
def Obstruction (m : ℕ) (a : ℕ → ℕ) (z : ℕ) : Prop :=
  ∃ i n d r g A B y : ℕ,
    Previous m a n i d r ∧ 1 < g ∧ 0 < A ∧ 0 < B ∧
    a n = g*A ∧ clock m n = g*B ∧ Nat.gcd (a n) (clock m n) = g ∧
    (let C := B+m*A
     d ∣ C*r+m*A ∧ r < C.minFac ∧ d+B ≤ C*C.minFac) ∧
    a (n+1) = y ∧ z = n+1+y ∧ y < (clock m z).minFac ∧ ¬(clock m z).Prime

theorem bad_iff (hm : 1 ≤ m) (ha : Orbit m a) {z : ℕ} (hz3 : 3 ≤ z) :
    (a z = 0 ∧ ¬(clock m z).Prime) ↔ Obstruction m a z := by
  have ht : 1 < clock m z := lt_of_lt_of_le (by omega) (clock_ge hm z)
  constructor
  · rintro ⟨hz,bad⟩
    obtain ⟨n,g,y,last⟩ := previous hm ha z hz3
    have hp := restart_safe hm ha last hz bad
    have hn : 3 ≤ n := by
      have := last.index
      have : n ≠ 2 := by intro h; rw [h,two ha] at hp; omega
      omega
    obtain ⟨i,d,r,h⟩ := previous hm ha n hn
    have hv := last.jump
    have hd1 : g ∣ a n := hv ▸ Nat.gcd_dvd_left _ _
    have hd2 : g ∣ clock m n := hv ▸ Nat.gcd_dvd_right _ _
    obtain ⟨A,hx⟩ := hd1
    obtain ⟨B,hb⟩ := hd2
    have hA : 0 < A := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hx; omega)
    have hB : 0 < B := Nat.pos_of_ne_zero (by
      intro he; rw [he,mul_zero] at hb; have := clock_ge hm n; omega)
    have hy := last.height
    rw [hz,zero_add] at hy
    refine ⟨i,n,d,r,g,A,B,y,h,last.large,hA,hB,hx,hb,hv,
      predecessor_bound ha h hm hx hb hA hB,hy,last.distance,?_,bad⟩
    apply last.wait_lt (Nat.minFac_prime (ne_of_gt ht)).one_lt
    rw [hz,add_zero]; exact Nat.minFac_dvd _
  · rintro ⟨i,n,d,r,g,A,B,y,h,_,_,_,_,_,_,_,hy,he,hf,hc⟩
    have hze : n+1+a (n+1) = z := by omega
    have term := (terminal ha (show 1 ≤ n+1 by omega)
      (by rwa [hze] : 1 < clock m (n+1+a (n+1)))).mpr (by rwa [hy, ← he])
    have endpt := term _ le_rfl
    rw [hze, Nat.sub_self] at endpt
    exact ⟨endpt,hc⟩

theorem reduce (hm : 1 ≤ m) (ha : Orbit m a) {l : ℕ} (hl : 1 ≤ l) (hu : l ≤ 3)
    (early : l ≤ 2 → (clock m 2).Prime) :
    (∀ n, l ≤ n → a n = 0 → (clock m n).Prime) ↔
      ∀ z, 3 ≤ z → ¬ Obstruction m a z := by
  constructor
  · intro H z hz h
    obtain ⟨he,hc⟩ := (bad_iff hm ha hz).mpr h
    exact hc (H z (by omega) he)
  · intro H n hn he
    by_cases h : 3 ≤ n
    · exact of_not_not (fun hc => H n h ((bad_iff hm ha h).mp ⟨he,hc⟩))
    have h1 := ha.1
    have h2 : n = 2 := by
      by_contra hc
      rw [show n = 1 by omega] at he
      omega
    subst n
    exact early hn

#print axioms bad_iff
#print axioms reduce
end F03
