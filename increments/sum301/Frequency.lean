import LocalGaps
import Quadratic
import Seed

/-!
# Positive upper density of repeated trailing-zero counts
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301.Packing
open scoped Classical
open OMA.S_oeis_a301743 Crossings ZeroOrder

theorem congestion {a v : ℕ → ℕ} {r R : ℕ}
    (H : Laws a v r R) (n m M : ℕ) (mn : n ≤ M) (mm : m ≤ M)
    (large : 4*(digitStr a n).length < (digitStr a M).length)
    (minimal : ∀ l < m, (digitStr a l).length ≤ 2*(digitStr a n).length)
    (high : 2*(digitStr a n).length < (digitStr a m).length) :
    2*(Starts v M R n).card ≤ m+4+3*(Bad v M m).card := by
  classical
  let I := Starts v M R n
  have row (i : ℕ) : ∃ j, i ∈ I →
      R < j ∧ j < m ∧
      (digitStr (sums a) i).length ≤ (digitStr a j).length ∧
      (digitStr a j).length < (digitStr (sums a) (i+1)).length ∧
      ∃ t, Single v M t ∧ Inventory.Proper (a t) (a j) := by
    by_cases h : i ∈ I
    · obtain ⟨_,hi,hin,s1,s2⟩ := Finset.mem_filter.mp h
      obtain ⟨l,k,p,lt⟩ := Sum301.Packing.sort_pair (hin.trans_le mn) s1
      have sl : Single v M l := by
        rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact s1
        · exact s2
      obtain ⟨_,j,hj,hs,hp⟩ := Sum301.Packing.split_pair H hi p lt sl (by
        have hh := sum_length H.valid.1 (i+1)
        have small := length_mono a hin.le
        have small' := length_mono a (show i+1+1 ≤ n from hin)
        omega)
      have shorter : (D (a l)).length ≤ (D (sums a i)).length := by
        apply len_mono;rw [pair_sum p];exact Nat.le_add_right _ _
      have len := congrArg List.length hs
      rw [List.length_append] at len
      obtain ⟨d,w,hw,_⟩ := starts (H.valid.1 l)
      have pos : 0 < (D (a l)).length := by rw [hw,List.length_cons];omega
      have hle := len
      rw [step (sums a) i,List.length_append] at hle
      have small : j < m := by
        by_contra! hbad
        have low := length_mono a hbad
        have sum := sum_length H.valid.1 (i+1)
        have one := length_mono a hin.le
        have two := length_mono a (show i+1+1≤n from hin)
        omega
      exact ⟨j,fun _ => ⟨by omega,small,by omega,by omega,l,sl,hp⟩⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose f hf using row
  have strict : ∀ i ∈ I, ∀ j ∈ I, i < j → f i < f j := by
    intro i hi j hj lt
    by_contra! rev
    have x := (hf i hi).2.2.2.1
    have y := (hf j hj).2.2.1
    have h := length_mono (sums a) (show i+1 ≤ j from lt)
    have g := length_mono a rev
    omega
  have inj : Set.InjOn f ↑I := by
    intro i hi j hj he
    rcases lt_trichotomy i j with lt|eq|lt
    · exact False.elim ((strict i hi j hj lt).ne he)
    · exact eq
    · exact False.elim ((strict j hj i hi lt).ne he.symm)
  let S := I.image f
  have hS (j : ℕ) (h : j ∈ S) :
      R < j ∧ j < m ∧ ∃ t, Single v M t ∧ Inventory.Proper (a t) (a j) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h1,h2,_,_,h3⟩ := hf i hi
    exact ⟨h1,h2,h3⟩
  have he : S.card = (Starts v M R n).card := Finset.card_image_of_injOn inj
  have sub : S ⊆ insert (m-1) (S.erase (m-1)) := by
    intro i hi
    rcases eq_or_ne i (m-1) with eq|ne
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hi⟩)
  have extra := Finset.card_le_card sub
  have card := extra.trans (Finset.card_insert_le _ _)
  suffices est : 2*(S.erase (m-1)).card ≤ m+2+3*(Bad v M m).card by omega
  apply gaps v M m (S.erase (m-1)) (fun j hj => (hS j (Finset.mem_erase.mp hj).2).2.1)
  intro j h h' prev here nxt
  obtain ⟨hj,_,t,ht,pt⟩ := hS j (Finset.mem_erase.mp h).2
  obtain ⟨neq,mem⟩ := Finset.mem_erase.mp h'
  obtain ⟨_,low,u,hu,pu⟩ := hS (j+1) mem
  have cap : (digitStr (sums a) (j+1)).length < (digitStr a M).length := by
    have sum := sum_length H.valid.1 (j+1)
    have le := minimal (j+1) low
    have le' := minimal (j+1+1) (by omega)
    omega
  obtain ⟨l,k,p,lt⟩ := Sum301.Packing.sort_pair (low.trans_le mm) here
  rcases p with ⟨e1,e2⟩|⟨e1,e2⟩
  · subst l k
    exact Sum301.Packing.high_forbidden H hj (Or.inl ⟨rfl,rfl⟩) lt prev here here hu pu cap
  · subst l k
    exact Sum301.Packing.high_forbidden H hj (Or.inr ⟨rfl,rfl⟩) lt prev here nxt ht pt cap


theorem bad_mono (v : ℕ → ℕ) {n M : ℕ} (h : n ≤ M) :
    (Bad v M n).card ≤ (Bad v M M).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨lo,p⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp lo).trans_le h),p⟩

theorem upper {a v : ℕ → ℕ} {r R : ℕ} (H : Laws a v r R)
    (n M : ℕ) (hn : 100*(R+3) ≤ n) (nm : n ≤ M) (mm : M ≤ 3*n)
    (few : 128*(Bad v M M).card ≤ M)
    (large : 4*(digitStr a n).length < (digitStr a M).length) :
    (digitStr a (9*n/5)).length ≤ 2*(digitStr a n).length := by
  classical
  by_contra! violation
  have ex : ∃ m, 2*(digitStr a n).length < (digitStr a m).length := ⟨_,lt_of_le_of_lt (by omega) large⟩
  let m := Nat.find ex
  have h : 2*(digitStr a n).length < (digitStr a m).length := Nat.find_spec ex
  have early : m ≤ 9*n/5 := Nat.find_min' ex violation
  have low : m ≤ M := Nat.find_min' ex (lt_of_le_of_lt (by omega) large)
  have prior : ∀ l < m, (digitStr a l).length ≤ 2*(digitStr a n).length :=
    fun _ h => le_of_not_gt (Nat.find_min ex h)
  have key := congestion H n m M nm low large prior h
  have start := enough_starts v M R n
  have small := bad_mono v nm
  have small' := bad_mono v low
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem positive_upper {a v : ℕ → ℕ} {r R : ℕ} (H : Laws a v r R) (N : ℕ) :
    ∃ n ≥ N, n < 128*(Bad v n n).card := by
  by_contra! small
  let L := N+100*(R+3)
  have three (n : ℕ) (hn : L ≤ n) :
      (digitStr a (3*n)).length ≤ 8*(digitStr a n).length := by
    by_contra! jump
    unfold L at hn
    have few := small (3*n) (by omega)
    have hsmall : 100*(R+3) ≤ n := (Nat.le_add_left _ N).trans hn
    have turn : n ≤ 9*n/5 := by omega
    have once := upper H n (3*n) hsmall (by omega) le_rfl few (by omega)
    have twice := upper H (9*n/5) (3*n) (hsmall.trans turn)
      (by omega) (Nat.mul_le_mul_left 3 turn) few (by omega)
    have mono := length_mono a (show 3*n ≤ 9*(9*n/5)/5 by omega)
    omega
  have big (i : ℕ) : v i < (D (a i)).length := by
    have lo := Nat.le_of_dvd (H.valid.1 i) (H.ord i).1
    simp only [D,List.length_reverse]
    exact (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr lo
  apply clash (fun i => (digitStr a (3*i)).length) L
  · intro n hn
    have few := small (3*n) (by unfold L at hn;omega)
    exact quadratic big n (by omega)
  · intro n hn
    exact three (3*n) (by omega)

theorem greedy_frequency {a v : ℕ → ℕ} (ha : IsLexEarliest a)
    (ord : ∀ i, Exact (a i) (v i)) (N : ℕ) :
    ∃ n ≥ N, n < 128*(Bad v n n).card := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have lead : ∀ i ≥ 11, (digitStr a (i+1)).length < (digitStr (sums a) i).length := by
    intro i hi
    have base : (digitStr a (11+1)).length < (digitStr (sums a) 11).length := by
      rw [(Sum301.Trace.seed_correct ha).2.2.2.1,List.length_append]
      exact Nat.lt_add_of_pos_right (by decide)
    have hm := Inventory.lead_monotone a hi
    omega
  exact positive_upper (a:=a) (v:=v) (r:=12) (R:=12)
    ⟨hv,Inventory.guards ha hv,ord,le_rfl,fun i hi => lead i (by omega)⟩ N

end Sum301.Packing

namespace Sum301.Packing
open OMA.S_oeis_a301743 ZeroOrder
open scoped Classical

noncomputable def trailing (x : ℕ) : ℕ :=
  if hp : 0 < x then Nat.find (exists_order x hp) else 0

theorem trailing_exact {x : ℕ} (h : 0 < x) : Exact x (trailing x) := by
  unfold trailing
  rw [dif_pos h]
  exact Nat.find_spec (exists_order x h)

/-- This is a finite-prefix count. The matching position is also
strictly below n and differs from the counted position. -/
noncomputable def repeated (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => ∃ j < n, j ≠ i ∧ trailing (a j) = trailing (a i))

theorem repeated_frequency {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ n ≥ N, n < 128 * (repeated a n).card := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  let v (i) := trailing (a i)
  obtain ⟨n,hn,h⟩ := greedy_frequency (v:=v) ha (fun i => trailing_exact (hv.1 i)) N
  have sub : Bad v n n ⊆ repeated a n := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    unfold Single at h2
    push Not at h2
    obtain ⟨j,hj,he,hne⟩ := h2
    exact Finset.mem_filter.mpr ⟨h1,j,hj,Ne.symm hne,he.symm⟩
  exact ⟨n,hn,h.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card sub))⟩

end Sum301.Packing
