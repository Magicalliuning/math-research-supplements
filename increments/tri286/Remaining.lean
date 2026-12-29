import Gate

/-! The priority measure counts actual unspent smaller values in
the chosen column. Existence of further opportunities is a separate
condition on the greedy orbit. -/
namespace Tri286.Gate
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

noncomputable def unspent (v : ℕ) (c : ℤ) (n : ℕ) : Finset ℕ :=
  (range v).filter (fun w => ¬ ∃ i : ℕ, |c| ≤ i ∧ i < n ∧ V i c=w)

lemma shrinks (v : ℕ) (c : ℤ) {n m : ℕ} (h : n ≤ m) :
    unspent v c m ⊆ unspent v c n := by
  intro w hw
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨h₁,?_⟩
  rintro ⟨i,hi,hlt,hv⟩
  exact h₂ ⟨i,hi,hlt.trans_le h,hv⟩

theorem spend {r : ℕ → ℕ} {v : ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (n : ℕ) (slot : openAt r c n) (pending : ¬ hitBy v c n) :
    (unspent v c (n+1)).card < (unspent v c n).card := by
  apply card_lt_card
  refine ⟨shrinks _ _ (by omega),?_⟩
  intro rev
  have h : V n c ∈ unspent v c n := by
    refine mem_filter.mpr ⟨mem_range.mpr (usable hr c n slot pending),?_⟩
    rintro ⟨i,hi,lt,he⟩
    exact lt.ne (column_unique c i n hi slot.1 he)
  exact (mem_filter.mp (rev h)).2 ⟨n,slot.1,Nat.lt_succ_self n,rfl⟩

theorem recurring_hit {r : ℕ → ℕ} {v : ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (again : ∀ T, ∃ n ≥ T, openAt r c n) :
    ∃ n : ℕ, |c| ≤ n ∧ V n c=v := by
  by_contra miss
  have pending (n : ℕ) : ¬ hitBy v c n := by
    rintro ⟨m,hm,_,he⟩
    exact miss ⟨m,hm,he⟩
  have drops (b : ℕ) : ∀ t : ℕ, (unspent v c t).card = b → False := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro t he
      obtain ⟨n,hn,h⟩ := again t
      have lt := (spend hr c n h (pending n)).trans_le (card_le_card (shrinks v c hn))
      exact ih _ (lt.trans_eq he) (n+1) rfl
  exact drops _ 0 rfl

/-- Conversely, a permanent omission has a tail with no opportunities.
The absence of later opportunities alone does not prove an omission. -/
theorem closed_tail {r : ℕ → ℕ} {v : ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (miss : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c=v) :
    ∃ T, ∀ n ≥ T, ¬ openAt r c n := by
  by_contra! h
  exact miss (recurring_hit hr c h)

end Tri286.Gate
