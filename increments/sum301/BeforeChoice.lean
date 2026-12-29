import Opportunities
import Window

/-!
# Reading the next window before the greedy choice
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Inventory
open Sum301 Sum301.Crossings OMA.S_oeis_a301743

/-- With n terms already fixed, use only the n-1 adjacent sums known
at that time. The first unconsumed digit after m must be nonzero. -/
def Before (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  ∃ d w, d ≠ 0 ∧ digitStr (sums a) (n-1) = digitStr a n ++ D m ++ d::w

theorem guards {a : ℕ → ℕ} (ha : IsLexEarliest a) (hv : Valid a) : Guarded a 12 :=
  fun _ hi _ _ _ hm hd he =>
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha hv hi hm hd he

theorem before_window {a : ℕ → ℕ} (hv : Valid a) {n m : ℕ}
    (hit : Before a n m) : Window a n m := by
  obtain ⟨d,w,hd,he⟩ := hit
  let s := digitStr (sums a) (n-1)
  have pre : s <+: digitStr a s.length := by
    have hl := total_length hv.1 s.length
    rcases hv.2.2 s.length (n-1) with h|h
    · change digitStr a s.length <+: s at h
      rw [h.eq_of_length (le_antisymm h.length_le hl)]
    · exact h
  obtain ⟨v,hv'⟩ := pre
  refine ⟨s.length,d,w ++ v,hd,?_⟩
  have eq : s = digitStr a n ++ D m ++ d::w := he
  rw [←hv']
  exact (congrArg (fun l => l ++ v) eq).trans (by simp)

theorem sum_bound {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N m : ℕ} (hN : 12 ≤ N) (hm : 0 < m) (I : Finset ℕ)
    (late : ∀ n ∈ I, N ≤ n) (hits : ∀ n ∈ I, Before a n m)
    (absent : ∀ n ∈ I, ∀ i ≤ n, a i ≠ m) :
    I.card ≤ (left a (blockers m) N).card ∧ I.card ≤ (D m).length-1 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have h := windows_bound hv.1 hv.2.1 (guards ha hv) hN hm I late
    (fun n hn => before_window hv (hits n hn)) absent
  exact ⟨h,h.trans ((Finset.card_le_card (Finset.sdiff_subset)).trans (blockers_size m))⟩

theorem first_missing {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {N n m : ℕ} (hN : 12 ≤ N) (hn : N ≤ n) (hm : 0 < m)
    (covered : ∀ x, 0 < x → x < m → ∃ i < N, a i = x)
    (fresh : ∀ i < n, a i ≠ m) (hit : Before a n m) : a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  rcases offer hv.1 (guards ha hv) (hN.trans hn) hm (before_window hv hit) fresh with h|h
  · exact h
  · classical
    have hs := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
    obtain ⟨i,hi,he⟩ := covered _ (hv.1 n) hs
    exact False.elim ((hi.trans_le hn).ne (hv.2.1 he))

/-- At any fixed index, the stream-length lead can only increase. -/
theorem lead_monotone (a : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    (digitStr (sums a) i).length + (digitStr a (j+1)).length ≤
    (digitStr (sums a) j).length + (digitStr a (i+1)).length := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h : (D (a (j+1))).length ≤ (D (sums a j)).length :=
      len_mono (Nat.le_add_left _ _)
    rw [step a (j+1),step (sums a) j,List.length_append,List.length_append]
    omega

/-- A full permutation supplies arbitrarily late carries, by hitting
a large all-nine value as the next term. -/
theorem late_carry {a : ℕ → ℕ} (pos : ∀ i, 0 < a i)
    (onto : ∀ m, 0 < m → ∃ n, a n = m) (N : ℕ) :
    ∃ j ≥ N, (D (a (j+1))).length < (D (sums a j)).length := by
  let H := (Finset.range (N+1)).sup a
  let k := H+2
  have high : H+2 < 10^k := Nat.lt_pow_self (by decide)
  obtain ⟨i,hi⟩ := onto (10^k-1) (by omega)
  have big : N < i := by
    by_contra! h
    have hle : a i ≤ H := Finset.le_sup (f:=a) (Finset.mem_range.mpr (by omega : i<N+1))
    omega
  cases i with
  | zero => omega
  | succ j =>
    refine ⟨j,by omega,?_⟩
    simp only [D,List.length_reverse]
    have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) (a (j+1))).mpr
      (show a (j+1) < 10^k by omega)
    have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) (sums a j)).mpr
      (show 10^k ≤ sums a j by unfold sums;have := pos j;omega)
    exact h1.trans_lt h2

theorem unbounded_lead {a : ℕ → ℕ} (hv : Valid a)
    (onto : ∀ m, 0 < m → ∃ n, a n = m) (L : ℕ) :
    ∃ i, (digitStr a (i+1)).length + L ≤ (digitStr (sums a) i).length := by
  have aux (t : ℕ) : ∃ n, (digitStr a (n+1)).length + t ≤
      (digitStr (sums a) n).length + (digitStr a 1).length := by
    induction t with
    | zero => exact ⟨0,by simp [digitStr]⟩
    | succ t ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨j,hnj,hc⟩ := late_carry hv.1 onto n
      have h := lead_monotone a hnj
      refine ⟨j+1,?_⟩
      rw [step a (j+1),step (sums a) j,List.length_append,List.length_append]
      omega
  obtain ⟨n,hn⟩ := aux (L+(digitStr a 1).length)
  exact ⟨n,by omega⟩


theorem late_before {a : ℕ → ℕ} (hv : Valid a)
    (onto : ∀ m, 0 < m → ∃ n, a n = m)
    {m : ℕ} (hm : 0 < m) (N : ℕ) : ∃ n ≥ N, Before a n m := by
  obtain ⟨i,hi⟩ := unbounded_lead hv onto ((D m).length + 1)
  let H := (Finset.range (N+i+1)).sup a
  let p := 1+10*m
  have hp : 0 < p := by unfold p;omega
  obtain ⟨n,hn⟩ := onto (10^H*p) (by positivity)
  have big : N+i+1 ≤ n := by
    by_contra! h
    have l : a n ≤ H := Finset.le_sup (f:=a) (Finset.mem_range.mpr h)
    have := (Nat.lt_pow_self (n:=H) (by decide : 1 < 10)).trans_le
      (Nat.le_mul_of_pos_right _ hp)
    omega
  have he := Nat.digits_append_zeroes_append_digits (b:=10) (n:=0) (k:=H) (by decide) hp
  simp only [Nat.digits_zero,List.length_nil,Nat.zero_add,List.nil_append] at he
  have hd : Nat.digits 10 p = 1 :: Nat.digits 10 m :=
    Nat.digits_add 10 (by decide) 1 m (by decide) (Or.inl (by decide))
  rw [hd,←hn] at he
  let U := digitStr a n ++ D m ++ [1]
  have hpre : U <+: digitStr a (n+1) := by
    rw [step]
    unfold U D
    rw [←he,List.reverse_append,List.reverse_cons]
    exact ⟨List.replicate H 0,by simp⟩
  have hl : U.length ≤ (digitStr (sums a) (n-1)).length := by
    have hh := lead_monotone a (show i ≤ n-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    simp only [U,List.length_append,List.length_singleton]
    omega
  have fit : U <+: digitStr (sums a) (n-1) := by
    rcases hv.2.2 (n+1) (n-1) with h|h
    · exact hpre.trans h
    · change digitStr (sums a) (n-1) <+: digitStr a (n+1) at h
      rcases List.prefix_or_prefix_of_prefix hpre h with h'|h'
      · exact h'
      · rw [h'.eq_of_length (le_antisymm h'.length_le hl)]
  obtain ⟨w,hw⟩ := fit
  refine ⟨n,by omega,1,w,by decide,?_⟩
  rw [←hw]
  simp [U]

/-- For an omitted m, every legal offer uses up a remaining blocker.
An infinite family of offers is impossible by strict descent. -/
theorem infinite_offers {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (recur : ∀ N, ∃ n ≥ N, Before a n m) :
    ∃ i, a i = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  classical
  by_contra! miss
  let F := fun n => (left a (blockers m) n).card
  have ex : ∃ v, ∃ n ≥ 12, F n = v := ⟨F 12,12,le_rfl,rfl⟩
  obtain ⟨N,hN,h⟩ := Nat.find_spec ex
  obtain ⟨n,hn,hit⟩ := recur N
  have drop : F (n+1) < F n := window_descent hv.1 hv.2.1 (guards ha hv)
    (hN.trans hn) hm (before_window hv hit) (fun i _ => miss i)
  have le : F n ≤ F N := Finset.card_le_card (sub hn)
  have min : Nat.find ex ≤ F (n+1) := Nat.find_min' ex ⟨n+1,by omega,rfl⟩
  omega

theorem prechoice_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
      ∀ m, 0 < m → ∀ N, ∃ n ≥ N, Before a n m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  exact ⟨fun h _ hm => late_before hv h.2.2 hm,
    fun h => ⟨hv.2.1,hv.1,fun m hm => infinite_offers ha hm (h m hm)⟩⟩

end Inventory
