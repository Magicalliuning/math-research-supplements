import EndLifting

/-!
# Bounded shifts from long adjacent sums to genuine suffixes
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301.Transport
open Crossings OMA.S_oeis_a301743

/-- A digit indexed from the units position. -/
def digit (x k : ℕ) := (x/10^k)%10

theorem width (x : ℕ) : x < 10^(D x).length := by
  simp only [D,List.length_reverse]
  exact (Nat.digits_length_le_iff (by decide : 1<10) x).mp le_rfl

theorem chop {x y n : ℕ} (hx : x < 10^n) (k : ℕ) :
    digit (x+10^n*y) (n+k) = digit y k := by
  simp only [digit,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity : 0 < 10^n),
    Nat.div_eq_of_lt hx,Nat.zero_add]

theorem low {x y n k : ℕ} (hk : k < n) :
    digit (x+10^n*y) k = digit x k := by
  have e : 10^n*y = 10^k*(10*(10^(n-(k+1))*y)) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_succ,←pow_add,
      Nat.add_sub_of_le (show k+1 ≤ n by omega)]
  unfold digit
  rw [e,Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]

theorem wide {a : ℕ → ℕ} (ha : Valid a) (K : ℕ) :
    ∃ N, ∀ i ≥ N, K < (D (a i)).length := by
  obtain ⟨N,hN⟩ := late_large ha.2.1 (10^K)
  refine ⟨N,fun i hi => ?_⟩
  simp only [D,List.length_reverse]
  exact (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr (hN i hi)

/-- For a fixed width and a prescribed lower time bound on the returned
term, a bounded right shift of every sufficiently late adjacent sum
has the same low digits as a real term beyond that bound. -/
theorem bounded_shift {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    (K N : ℕ) : ∃ H I, ∀ i ≥ I, ∃ j ≥ N, ∃ h ≤ H,
      ∀ k ≤ K, digit (sums a i) (h+k) = digit (a j) k := by
  obtain ⟨M,hM⟩ := wide ha K
  let H := (Finset.range (N+M)).sup (fun i => (D (a i)).length)
  obtain ⟨L,hL⟩ := wide ha (H+K)
  obtain ⟨A,hA⟩ := ahead ha
  refine ⟨H,N+M+L+A+s,?_⟩
  intro i hi
  obtain ⟨j,hj,p,hp,e⟩ := Ends.cut_value cut ha (by omega : s ≤ i) (hA i (by omega))
  have sum_len : H+K < (D (sums a i)).length := (hL i (by omega)).trans_le (len_mono (Nat.le_add_right (a i) (a (i+1))))
  have local_eq (t : ℕ) (ht : t ≤ H+K) :
      digit (sums a i) t = digit (p+10^(D p).length*V (digitStr a (j+1))) t := by
    rw [← e,last,low (ht.trans_lt sum_len)]
  by_cases ph : (D p).length ≤ H
  · refine ⟨j,by omega,_,ph,?_⟩
    intro k hk
    rw [local_eq _ (Nat.add_le_add ph hk),chop (width p),last,
      low (hk.trans_lt (hM j (by omega)))]
  · rcases hp with rfl|⟨l,rfl⟩
    · simp [D] at ph
    have hlate : N+M ≤ l := by
      by_contra! hh
      exact ph (Finset.le_sup (f:=fun i => (D (a i)).length) (Finset.mem_range.mpr hh))
    refine ⟨l,by omega,0,by omega,?_⟩
    intro k hk
    rw [Nat.zero_add,local_eq _ (by omega),low (hk.trans_lt (hM l (by omega)))]

/-- When the eventual units alphabet excludes zero, every fixed number
of final positions eventually uses just that alphabet. -/
theorem stack {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    (R : ℕ → Prop) (nz : ∀ x, R x → x ≠ 0)
    (eventually : ∃ N, ∀ i ≥ N, R (a i%10)) (K : ℕ) :
    ∃ I, ∀ i ≥ I, ∀ k ≤ K, R (digit (a i) k) := by
  obtain ⟨N,hN⟩ := eventually
  induction K with
  | zero =>
    refine ⟨N,?_⟩
    intro i hi k hk
    simpa [digit, Nat.eq_zero_of_le_zero hk] using hN i hi
  | succ K ih =>
    obtain ⟨M,hM⟩ := ih
    let B := (Finset.range M).sup a
    obtain ⟨J,hJ⟩ := late_large ha.2.1 (10*(B+1))
    refine ⟨N+s+J,?_⟩
    intro i hi k hk
    have h := hN i (by omega)
    cases k with
    | zero => simpa [digit] using h
    | succ k =>
      have big : B < a i/10 := by have := hJ i (by omega);omega
      obtain ⟨l,_,hl⟩ := cut_quotient cut (t:=0) (y:=a i) (by omega : s ≤ i)
        (by simp) (nz _ h) (by omega)
      have le : M ≤ l := by
        by_contra! lt
        have he : a l ≤ B := Finset.le_sup (f:=a) (Finset.mem_range.mpr lt)
        omega
      have res := hM l le k (by omega)
      unfold digit at res ⊢
      rwa [hl,Nat.div_div_eq_div_mul,←pow_succ'] at res

theorem digit_add (x y k : ℕ) :
    ∃ c ≤ 1, digit (x+y) k = (digit x k + digit y k + c)%10 := by
  let b := 10^k
  have hb : 0 < b := by unfold b; positivity
  let c := (x%b + y%b)/b
  have hc : c < 2 := (Nat.div_lt_iff_lt_mul hb).mpr
    (by have := Nat.mod_lt x hb;have := Nat.mod_lt y hb;omega)
  have e : (x+y)/b = c+(x/b+y/b) := by
    have g : x+y = x%b+y%b+b*(x/b+y/b) := by
      rw [Nat.mul_add];have := Nat.mod_add_div x b;have := Nat.mod_add_div y b;omega
    rw [g,Nat.add_mul_div_left _ _ hb]
  refine ⟨c,by omega,?_⟩
  change ((x+y)/b)%10 = (x/b%10+y/b%10+c)%10
  rw [e,Nat.add_comm c,Nat.add_mod (x/b+y/b),Nat.add_mod (x/b) (y/b),
    ←Nat.add_mod]

end Sum301.Transport
