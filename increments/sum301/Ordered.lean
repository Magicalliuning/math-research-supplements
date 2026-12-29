import BeforeChoice

/-!
# The oldest missing guarded prefix wins
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Inventory
open Sum301 OMA.S_oeis_a301743

theorem spent_before {a : ℕ → ℕ} {r : ℕ} (guard : Guarded a r) {n : ℕ}
    (hn : r ≤ n) {x : ℕ} (hx : x ∈ blockers (a n)) : ∃ i < n, a i=x := by
  classical
  obtain ⟨hh,d,v,hd,he⟩ := Finset.mem_filter.mp hx
  exact guard n hn _ d v (Finset.mem_Ico.mp hh).1 hd he

theorem choice_iff {a : ℕ → ℕ} {r : ℕ} (pos : ∀ i, 0 < a i)
    (inj : Function.Injective a) (guard : Guarded a r) {n m : ℕ}
    (hn : r ≤ n) (hm : 0 < m) (hit : Window a n m) :
    a n = m ↔ (∀ i < n, a i ≠ m) ∧ left a (blockers m) n = ∅ := by
  constructor
  · intro e
    refine ⟨fun i hi he => hi.ne (inj (he.trans e.symm)),?_⟩
    rw [←e]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h,hnew⟩ := mem_left.mp hx
    obtain ⟨i,hi,he⟩ := spent_before guard hn h
    exact hnew i hi he
  · rintro ⟨fresh,empty⟩
    rcases offer pos guard hn hm hit fresh with h|h
    · exact h
    have e : a n ∈ left a (blockers m) n :=
      mem_left.mpr ⟨h,fun i hi h' => hi.ne (inj h')⟩
    simp [empty] at e

/-- Guarded cuts of one word form a chain. Even when opportunities
are separated by other choices, unsuccessful choices grow strictly
along that chain. -/
theorem chain {a : ℕ → ℕ} {r : ℕ} (pos : ∀ i, 0 < a i)
    (inj : Function.Injective a) (guard : Guarded a r)
    {n k m : ℕ} (hn : r ≤ n) (hk : n < k) (hm : 0 < m)
    (one : Window a n m) (two : Window a k m) (miss : ∀ i ≤ k, a i ≠ m) :
    Proper (a n) (a k) ∧ a n < a k := by
  classical
  have H (i : ℕ) (lo : r ≤ i) (hi : i ≤ k) (h : Window a i m) : Proper (a i) m :=
    (Finset.mem_filter.mp ((offer pos guard lo hm h (fun j hj => miss j (hj.le.trans hi))).resolve_left
      (miss i hi))).2
  obtain ⟨d,v,hd,he⟩ := H n hn hk.le one
  obtain ⟨e,w,he',hw⟩ := H k (hn.trans hk.le) le_rfl two
  rcases compare hd he' (he.symm.trans hw) with h|h|⟨d',v',hd',eq⟩
  · exact False.elim (hk.ne (inj h))
  · exact ⟨h,proper_lt h⟩
  · obtain ⟨j,hj,hjk⟩ := guard n hn _ _ _ (pos k) hd' eq
    exact False.elim ((hj.trans hk).ne (inj hjk))

theorem prechoice_exact {a : ℕ → ℕ} (ha : IsLexEarliest a) {n m : ℕ}
    (hn : 12 ≤ n) (hm : 0 < m) (hit : Before a n m) :
    a n = m ↔ (∀ i < n, a i ≠ m) ∧ left a (blockers m) n = ∅ := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  exact choice_iff hv.1 hv.2.1 (guards ha hv) hn hm (before_window hv hit)

end Inventory
#print axioms Inventory.spent_before
#print axioms Inventory.choice_iff
#print axioms Inventory.chain
#print axioms Inventory.prechoice_exact
