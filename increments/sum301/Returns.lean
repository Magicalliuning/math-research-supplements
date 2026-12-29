import Significant
import PrefixGrowth

/-!
# A fixed nonzero digit in arbitrarily late returns

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The guarded cut property is used separately from stream validity.
-/

namespace Sum301

theorem peel (x : ℕ) (hx : 0 < x) : ∃ t y, x = 10^t*y ∧ y%10 ≠ 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x%10=0
    · obtain ⟨t,y,hy,hn⟩ := ih (x/10) (by omega) (by omega)
      refine ⟨t+1,y,?_,hn⟩
      rw [pow_succ',Nat.mul_assoc,←hy]
      omega
    · exact ⟨0,x,by simp,h⟩

/-- A direct child uses exactly one further nonzero digit, followed
only by zeroes. -/
def Child (a : ℕ → ℕ) (i j d t : ℕ) : Prop :=
  i < j ∧
  a j = 10^t * (d + 10*a i) ∧
  (Nat.digits 10 (a j)).reverse = (Nat.digits 10 (a i)).reverse ++ d :: List.replicate t 0

theorem child_of_large_part {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    {j N B : ℕ} (hj : r ≤ j) (pos : 0 < a j)
    (large : ∀ x t, a j = 10^t*x → 10*(B+1) ≤ x)
    (early : ∀ i < N, a i ≤ B) :
    ∃ i ≥ N, ∃ d < 10, d ≠ 0 ∧ ∃ t, B < a i ∧ Child a i j d t := by
  obtain ⟨t,y,hy,hn⟩ := peel _ pos
  have hq : B < y/10 := by have := large y t hy;omega
  have e : (Nat.digits 10 (a j)).reverse =
      (Nat.digits 10 (y/10)).reverse ++ y%10 :: List.replicate t 0 := by
    have hh := Nat.digits_append_zeroes_append_digits (b:=10) (k:=t)
      (n:=0) (by decide) (show 0 < y by omega)
    simp only [Nat.digits_zero,List.length_nil,Nat.zero_add,List.nil_append] at hh
    have hd := Nat.digits_add 10 (by decide) (y%10) (y/10) (by omega) (Or.inl hn)
    rw [Nat.mod_add_div] at hd
    rw [hy,←hh,hd,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc]
    rfl
  obtain ⟨i,hi,he⟩ := cut j hj _ _ _ (by omega : 0 < y/10) hn e
  have hNi : N ≤ i := by
    by_contra! h
    have := early i h
    omega
  refine ⟨i,hNi,y%10,by omega,hn,t,by omega,hi,?_,?_⟩
  · rw [he,Nat.mod_add_div];exact hy
  · rw [he];exact e

theorem arbitrary_late_child {a : ℕ → ℕ} {r : ℕ} (ha : OMA.S_oeis_a301743.Valid a)
    (cut : Guarded a r) (N : ℕ) :
    ∃ d < 10, d ≠ 0 ∧ ∃ i ≥ N, ∃ j t, N < a i ∧ Child a i j d t := by
  let B := max N ((Finset.range N).sup a)
  obtain ⟨j,hj,hl⟩ := Crossings.unbounded_parts ha r (10*(B+1))
  have he (i : ℕ) (hi : i < N) : a i ≤ B :=
    le_trans (Finset.le_sup (f:=a) (Finset.mem_range.mpr hi)) (le_max_right _ _)
  obtain ⟨i,hi,d,hd,hn,t,hbig,hc⟩ := child_of_large_part cut hj (ha.1 _) hl he
  exact ⟨d,hd,hn,i,hi,j,t,lt_of_le_of_lt (le_max_left _ _) hbig,hc⟩

/-- The digit d is chosen before the bound N. Both the parent index
and its value escape every finite set. -/
theorem fixed_digit {a : ℕ → ℕ} {r : ℕ} (ha : OMA.S_oeis_a301743.Valid a)
    (cut : Guarded a r) :
    ∃ d < 10, d ≠ 0 ∧ ∀ N, ∃ i ≥ N, ∃ j t, N < a i ∧ Child a i j d t := by
  by_contra! no
  have bound (d : ℕ) : ∃ M, d < 10 → d ≠ 0 →
      ∀ i ≥ M, ∀ j t, M < a i → ¬ Child a i j d t := by
    by_cases h : d < 10 ∧ d ≠ 0
    · obtain ⟨M,hM⟩ := no d h.1 h.2
      exact ⟨M,fun _ _ => hM⟩
    · exact ⟨0,fun hd hn => (h ⟨hd,hn⟩).elim⟩
  choose f hf using bound
  obtain ⟨d,hd,hn,i,hi,j,t,hbig,hc⟩ :=
    arbitrary_late_child ha cut ((Finset.range 10).sup f)
  have hle := Finset.le_sup (f:=f) (Finset.mem_range.mpr hd)
  exact hf d hd hn i (hle.trans hi) j t (hle.trans_lt hbig) hc

end Sum301
