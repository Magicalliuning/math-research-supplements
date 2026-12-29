import OMAStatements.S_oeis_a301743

/-!
# Decimal crossings of adjacent-sum streams

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
For the sequence problem of Eric Angelini and Jean-Marc Falcoz,
https://oeis.org/A301743. These arguments use validity alone.
-/

namespace Sum301.Crossings
open OMA.S_oeis_a301743

def D (x : ℕ) := (Nat.digits 10 x).reverse
def V (w : List ℕ) := Nat.ofDigits 10 w.reverse
def sums (a : ℕ → ℕ) (i : ℕ) := a i + a (i+1)

theorem concat (u v : List ℕ) : V (u ++ v) = V v + 10^v.length * V u := by
  simp only [V,List.reverse_append,Nat.ofDigits_append,List.length_reverse]

theorem eval_digits (x : ℕ) : V (D x) = x := by
  simp [D,V,Nat.ofDigits_digits]

theorem step (a : ℕ → ℕ) (n : ℕ) : digitStr a (n+1) = digitStr a n ++ D (a n) := by
  simp [digitStr,D,List.range_succ]

theorem last (a : ℕ → ℕ) (n : ℕ) :
    V (digitStr a (n+1)) = a n + 10^(D (a n)).length * V (digitStr a n) := by
  rw [step,concat,eval_digits]

theorem starts {x : ℕ} (hx : 0 < x) : ∃ d u, D x = d::u ∧ d ≠ 0 := by
  have hn : (Nat.digits 10 x) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have nz := Nat.getLast_digit_ne_zero 10 hx.ne'
  rw [List.getLast_eq_head_reverse hn] at nz
  have hd : D x ≠ [] := fun e => hn (List.reverse_eq_nil_iff.mp e)
  exact ⟨_,_,(List.cons_head_tail hd).symm,nz⟩

theorem len_mono {x y : ℕ} (h : x ≤ y) : (D x).length ≤ (D y).length := by
  simp only [D,List.length_reverse]
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
    (h.trans_lt ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mp le_rfl))

theorem late_large {a : ℕ → ℕ} (inj : Function.Injective a) (B : ℕ) :
    ∃ N, ∀ i ≥ N, B ≤ a i := by
  classical
  let g := Function.invFun a
  refine ⟨(Finset.range B).sup g+1,?_⟩
  intro i hi
  by_contra! h
  have le : g (a i) ≤ (Finset.range B).sup g :=
    Finset.le_sup (Finset.mem_range.mpr h)
  rw [show g (a i)=i from Function.leftInverse_invFun inj i] at le
  omega

theorem total_length {a : ℕ → ℕ} (pos : ∀ i, 0 < a i) (n : ℕ) :
    n ≤ (digitStr a n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨d,w,e,_⟩ := starts (pos n)
    rw [step,e,List.length_append,List.length_cons]
    omega

/-- Eventually the sum cut is strictly beyond the same-index term cut. -/
theorem ahead {a : ℕ → ℕ} (ha : Valid a) :
    ∃ N, ∀ i ≥ N, (digitStr a (i+1)).length < (digitStr (sums a) (i+1)).length := by
  obtain ⟨N,hN⟩ := late_large ha.2.1 (10^(D (a 0)).length)
  have comp (i : ℕ) : (digitStr a (i+1)).length ≤
      (D (a 0)).length + (digitStr (sums a) i).length := by
    induction i with
    | zero => simp [digitStr,D]
    | succ i ih =>
      have h : (D (a (i+1))).length ≤ (D (sums a i)).length :=
        len_mono (Nat.le_add_left _ _)
      rw [step a (i+1),step (sums a) i,List.length_append,List.length_append]
      omega
  refine ⟨N,?_⟩
  intro i hi
  have hg : (D (a 0)).length < (D (sums a i)).length := by
    by_contra! h
    have hs : sums a i < 10^(D (a 0)).length :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp (by simpa [D] using h)
    exact hs.not_ge ((hN i hi).trans (Nat.le_add_right _ _))
  rw [step (sums a) i,List.length_append]
  have := comp i
  omega

/-- Locate a cut, retaining the first nonzero digit on its right. -/
theorem locate {a : ℕ → ℕ} (ha : Valid a) {i : ℕ}
    (hg : (digitStr a (i+1)).length < (digitStr (sums a) (i+1)).length) :
    ∃ j ≥ i+1, ∃ w d v, d ≠ 0 ∧
      digitStr (sums a) (i+1) = digitStr a j ++ w ∧ D (a j) = w ++ d::v := by
  let s := digitStr (sums a) (i+1)
  have ex : ∃ n, s.length < (digitStr a n).length :=
    ⟨s.length+1, (total_length ha.1 _ : s.length+1 ≤ _)⟩
  have hhigh := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero =>
    rw [he] at hhigh
    simp [digitStr] at hhigh
  | succ j =>
    rw [he] at hhigh
    have hlow := le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))
    have hj : i+1 ≤ j := by
      by_contra! h
      have ht : (digitStr a (j+1)).length ≤ (digitStr a (i+1)).length := by
        induction i+1, (show j+1 ≤ i+1 from h) using Nat.le_induction with
        | base => exact le_rfl
        | succ n _ ih => rw [step a n,List.length_append];omega
      exact (hg.trans hhigh).not_ge ht
    have low : digitStr a j <+: s := by
      rcases ha.2.2 j (i+1) with h|h
      · exact h
      · change s <+: digitStr a j at h
        rw [h.eq_of_length (le_antisymm h.length_le hlow)]
    have high : s <+: digitStr a (j+1) := by
      rcases ha.2.2 (j+1) (i+1) with h|h
      · exact False.elim (hhigh.not_ge h.length_le)
      · exact h
    obtain ⟨w,hw⟩ := low
    obtain ⟨t,ht⟩ := high
    change s ++ t = digitStr a (j+1) at ht
    cases t with
    | nil => simp only [List.append_nil] at ht;exact False.elim (hhigh.ne (congrArg List.length ht))
    | cons d v =>
      have nonzero : d ≠ 0 := by
        obtain ⟨b,u,hb,hb0⟩ := starts (show 0 < sums a (i+1) from
          add_pos (ha.1 _) (ha.1 _))
        have hc : digitStr a (j+1) <+: digitStr (sums a) (i+1+1) ∨
            digitStr (sums a) (i+1+1) <+: digitStr a (j+1) := ha.2.2 _ _
        rw [←ht, step (sums a) (i+1),hb] at hc
        change s ++ d::v <+: s ++ b::u ∨ s ++ b::u <+: s ++ d::v at hc
        rw [List.prefix_append_right_inj,List.prefix_append_right_inj] at hc
        have eq : d=b := by
          rcases hc with ⟨l,h⟩|⟨l,h⟩
          · exact (List.cons.inj h).1
          · exact (List.cons.inj h).1.symm
        rwa [eq]
      refine ⟨j,hj,w,d,v,nonzero,hw.symm,?_⟩
      rw [step a j,←hw,List.append_assoc] at ht
      exact (List.append_cancel_left ht).symm


theorem long_of_dvd {x k : ℕ} (hp : 0 < x) (h : 10^k ∣ x) :
    10^k ∣ 10^(D x).length := by
  apply Nat.pow_dvd_pow
  have lt : x < 10^(D x).length := by
    simp only [D,List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp le_rfl
  have le := Nat.le_of_dvd hp h
  by_contra! bad
  exact lt.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 10) bad.le).trans le)

theorem last_dvd {a : ℕ → ℕ} {n k : ℕ} (hp : 0 < a n) (h : 10^k ∣ a n) :
    10^k ∣ V (digitStr a (n+1)) := by
  rw [last]
  exact dvd_add h (dvd_mul_of_dvd_left (long_of_dvd hp h) _)

def Vanishes (a : ℕ → ℕ) : Prop := ∀ k : ℕ, ∃ N, ∀ i ≥ N, 10^k ∣ a i

/-- If valuations tend to infinity, exact sum boundaries cannot persist.
Backward propagation does not require that consecutive boundaries
differ by a single term. -/
theorem misaligned {a : ℕ → ℕ} (ha : Valid a) (hv : Vanishes a) (N : ℕ) :
    ∃ i ≥ N, ∀ j ≥ i+1, digitStr (sums a) (i+1) ≠ digitStr a (j+1) := by
  by_contra! align
  let k := a N
  obtain ⟨M,hM⟩ := hv k
  have ext : ∀ n, (∀ i ≥ n, 10^k ∣ a i) → 10^k ∣ a N := by
    intro n
    induction n with
    | zero => exact fun h => h N (Nat.zero_le _)
    | succ n ih =>
      intro h
      by_cases e : N ≤ n
      · obtain ⟨j,hj,he⟩ := align n e
        have d := last_dvd (ha.1 j) (h j hj)
        rw [←he,last] at d
        have big : 10^k ≤ sums a n :=
          (Nat.le_of_dvd (ha.1 _) (h (n+1) le_rfl)).trans (Nat.le_add_left _ _)
        have len : k ≤ (D (sums a n)).length := by
          simp only [D,List.length_reverse]
          exact (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr big |>.le
        have d' := (Nat.dvd_add_iff_left
          (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 len) _)).mpr d
        have val := (Nat.dvd_add_iff_left (h (n+1) le_rfl)).mpr d'
        apply ih
        intro i hi
        rcases hi.eq_or_lt with hi|hi
        · rwa [←hi]
        · exact h i hi
      · exact h N (by omega)
  exact (Nat.lt_pow_self (by decide : 1 < 10)).not_ge (Nat.le_of_dvd (ha.1 N) (ext M hM))

/-- A genuine interior prefix at a sum cut with arbitrarily many terminal
zeroes and a nonzero digit still to come. -/
theorem deep_cuts {a : ℕ → ℕ} (ha : Valid a) (hv : Vanishes a) (N k : ℕ) :
    ∃ i ≥ N, ∃ j ≥ i+1, ∃ w d v, d ≠ 0 ∧ w ≠ [] ∧ 10^k ∣ V w ∧
      digitStr (sums a) (i+1) = digitStr a j ++ w ∧ D (a j) = w ++ d::v := by
  obtain ⟨U,hU⟩ := ahead ha
  obtain ⟨M,hM⟩ := hv k
  obtain ⟨i,hi,hno⟩ := misaligned ha hv (N+U+M)
  have hg := hU i (by omega)
  obtain ⟨j,hj,w,d,v,hd,hs,ht⟩ := locate ha hg
  cases j with
  | zero => omega
  | succ j =>
    have hn : w ≠ [] := by
      intro e
      rw [e,List.append_nil] at hs
      by_cases g : i+1 ≤ j
      · exact hno _ g hs
      · rw [show j=i by omega] at hs
        exact hg.ne (congrArg List.length hs.symm)
    have dv : 10^k ∣ sums a i := dvd_add (hM i (by omega)) (hM (i+1) (by omega))
    have d1 := last_dvd (a:=sums a) (n:=i)
      (show 0 < sums a i from add_pos (ha.1 _) (ha.1 _)) dv
    have d2 := last_dvd (ha.1 j) (hM j (by omega))
    rw [hs,concat] at d1
    exact ⟨i,by omega,j+1,hj,w,d,v,hd,hn,
      (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d2 _)).mpr d1,hs,ht⟩

end Sum301.Crossings
