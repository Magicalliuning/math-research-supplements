import Ordered
import Budget

/-!
# One guarded-window bound for A301743 and A303462
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

Uses the public erase303/Budget.lean at commit 77b683b4f5db9d447655c940e3d90590f1830b53,
including Suffix303.shared_iff by the A303462 project. The proof of the
erasure guarded cut follows the approach of Suffix303.append_earlier.
-/

namespace JointWindows
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
open Sum301

/-- The sum-queue blockers are exactly the common part of the two
erasure profiles. This is an equality for every target, before either
trajectory has spent any of the blockers. -/
theorem coincide (m : ℕ) :
    Inventory.blockers m = Suffix303.blockers m 0 ∩ Suffix303.blockers m 1 := by
  classical
  ext x
  rw [Suffix303.shared_iff]
  constructor
  · intro h
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp h
    have hl := Inventory.proper_short hp
    obtain ⟨d,v,hd,he⟩ := hp
    change word m = word x ++ d::v at he
    refine ⟨(Finset.mem_Ico.mp hx).1,hl,?_,?_⟩
    · intro j hj
      rw [he,List.getD_append _ _ _ _ hj]
    · rw [he,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
      exact hd
  · rintro ⟨hx,hl,agree,guard⟩
    have prefix_eq : (word m).take (word x).length = word x := by
      apply List.ext_getElem
      · rw [List.length_take_of_le hl.le]
      intro i hi hix
      rw [List.getElem_take]
      have h := agree i hix
      rw [List.getD_eq_getElem _ 0 hix,List.getD_eq_getElem _ 0 (hix.trans hl)] at h
      exact h.symm
    have split := List.take_append_drop (word x).length (word m)
    rw [prefix_eq] at split
    cases h : (word m).drop (word x).length with
    | nil =>
      rw [h,List.append_nil] at split
      have := congrArg List.length split
      omega
    | cons d v =>
      rw [h] at split
      rw [←split,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self] at guard
      have proper : Inventory.Proper x m := ⟨d,v,guard,split.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx,Inventory.proper_lt proper⟩,proper⟩

noncomputable def erased (k : ℕ) := a (k+1)

theorem erased_guard : Guarded erased 0 := by
  intro k _ m d v hm hd h
  change Suffix303.W k = word m ++ d::v at h
  have lt : (word m).length < (Suffix303.W k).length := by
    rw [h,List.length_append,List.length_cons];omega
  have fit : Fits (stream k) m := by
    apply Suffix303.compatible lt
    · intro j hj _
      rw [h,List.getD_append _ _ _ _ hj]
    · intro _
      rw [h,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
      exact hd
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (earlier hm fit (Suffix303.shorter lt))
  have ik := hi
  rw [terms_length] at ik
  have q := terms_getD_eq_a (N:=k) (n:=i+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,e] at q
  exact ⟨i,ik,q.symm⟩

theorem erasure_bound {m N : ℕ} (hm : 0 < m) (I : Finset ℕ)
    (late : ∀ n ∈ I, N ≤ n)
    (hits : ∀ n ∈ I, Inventory.Window erased n m)
    (absent : ∀ n ∈ I, ∀ i ≤ n, erased i ≠ m) :
    I.card ≤ (Inventory.left erased
      (Suffix303.blockers m 0 ∩ Suffix303.blockers m 1) N).card ∧
    I.card ≤ (word m).length - 1 := by
  have h := Inventory.windows_bound (fun i => (Erasure.step i).1.1)
    Suffix303.distinct_picks erased_guard (Nat.zero_le N) hm I late hits absent
  rw [←coincide]
  exact ⟨h,h.trans ((Finset.card_le_card Finset.sdiff_subset).trans (Inventory.blockers_size m))⟩

theorem sum_bound {g : ℕ → ℕ} (ha : OMA.S_oeis_a301743.IsLexEarliest g)
    {m N : ℕ} (hN : 12 ≤ N) (hm : 0 < m) (I : Finset ℕ)
    (late : ∀ n ∈ I, N ≤ n)
    (hits : ∀ n ∈ I, Inventory.Before g n m)
    (absent : ∀ n ∈ I, ∀ i ≤ n, g i ≠ m) :
    I.card ≤ (Inventory.left g
      (Suffix303.blockers m 0 ∩ Suffix303.blockers m 1) N).card ∧
    I.card ≤ (word m).length - 1 := by
  rw [←coincide]
  exact Inventory.sum_bound ha hN hm I late hits absent

/-- Do not use the smaller overlap for a one-phase erasure fit test.
This example compares static profiles, independently of reachability. -/
theorem one_phase_is_larger :
    43 ∈ Suffix303.blockers 73 1 ∧ 43 ∉ Inventory.blockers 73 := by
  rw [Suffix303.blocker_iff,coincide,Suffix303.shared_iff]
  unfold Suffix303.SameTest
  decide

/-- The same order restriction is valid on either trajectory for
literal guarded heads, even if the positions are far apart. -/
theorem erasure_chain {m n k : ℕ} (hm : 0 < m) (hn : n < k)
    (first : Inventory.Window erased n m) (second : Inventory.Window erased k m)
    (miss : ∀ i ≤ k, erased i ≠ m) :
    Inventory.Proper (erased n) (erased k) ∧ erased n < erased k :=
  Inventory.chain (fun i => (Erasure.step i).1.1) Suffix303.distinct_picks erased_guard
    (Nat.zero_le n) hn hm first second miss

theorem sum_chain {g : ℕ → ℕ} (ha : OMA.S_oeis_a301743.IsLexEarliest g)
    {m n k : ℕ} (hm : 0 < m) (hs : 12 ≤ n) (hn : n < k)
    (first : Inventory.Before g n m) (second : Inventory.Before g k m)
    (miss : ∀ i ≤ k, g i ≠ m) :
    Inventory.Proper (g n) (g k) ∧ g n < g k := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  exact Inventory.chain hv.1 hv.2.1 (Inventory.guards ha hv) hs hn hm
    (Inventory.before_window hv first) (Inventory.before_window hv second) miss

end JointWindows
#print axioms JointWindows.coincide
#print axioms JointWindows.erased_guard
#print axioms JointWindows.erasure_bound
#print axioms JointWindows.sum_bound
#print axioms JointWindows.one_phase_is_larger
#print axioms JointWindows.erasure_chain
#print axioms JointWindows.sum_chain
