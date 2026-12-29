import Powers

/-!
# Opportunity budgets with shared lower-priority competitors
Liuning Peng (Magicalliuning), with OpenAI Codex.

A selector consumes an object at most once, even when several labels allow it.
No distribution or independence of the labels is assumed.
-/
namespace WindowBudget
variable {X L : Type*} [DecidableEq X]

def pool (labels : Finset L) (allowed : L → Finset X) (used : Finset X) :=
  labels.biUnion allowed \ used

/-- The finite obstruction argument works for arbitrary kinds of opportunity.
The hit is allowed to precede the observation interval. -/
theorem force {f : ℕ → X} {label : ℕ → L} {allowed : L → Finset X}
    {used : ℕ → Finset X} {target : X} {labels : Finset L}
    {B N : ℕ} {cuts : Finset ℕ}
    (inj : Function.Injective f)
    (noRepeat : ∀ k ≥ B, f k ∉ used B)
    (mon : ∀ k ≤ N, used k ⊆ used N)
    (spent : ∀ k < N, f k ∈ used N)
    (slots : ∀ k ∈ cuts, B ≤ k ∧ k < N ∧ label k ∈ labels ∧
      (target ∉ used k → f k = target ∨ f k ∈ allowed (label k)))
    (large : (pool labels allowed (used B)).card < cuts.card) :
    target ∈ used N := by
  by_contra miss
  have sub : cuts.image f ⊆ pool labels allowed (used B) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lo,hi,tag,use⟩ := slots k hk
    rcases use (fun h => miss (mon k hi.le h)) with e|e
    · exact False.elim (miss (e ▸ spent k hi))
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨_,tag,e⟩,noRepeat k lo⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at h
  exact large.not_ge h

theorem decrease {labels : Finset L} {allowed : L → Finset X}
    {old new : Finset X} {p : L} {x : X}
    (tag : p ∈ labels) (fits : x ∈ allowed p)
    (fresh : x ∉ old) (book : x ∈ new) (mono : old ⊆ new) :
    (pool labels allowed new).card < (pool labels allowed old).card := by
  apply Finset.card_lt_card
  constructor
  · intro y hy
    obtain ⟨h,g⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨h,fun e => g (mono e)⟩
  · intro h
    have mem : x ∈ pool labels allowed old :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p,tag,fits⟩,fresh⟩
    exact (Finset.mem_sdiff.mp (h mem)).2 book
end WindowBudget

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- A slot is a property of the tape alone. Neither membership of the
target in the earlier inventory nor the next greedy choice occurs here. -/
def Chance (m k : ℕ) : Prop :=
  (word m).length < cut k ∧ Slot (stream k) (word m)

/-- At a slot for m, all smaller fit tests reduce to a test against m itself.
For equal widths the guard follows from the original slot. -/
def SameTest (p m x : ℕ) : Prop :=
  (∀ j < (word x).length, (p+j)%2 = 0 → (word x).getD j 0 = (word m).getD j 0) ∧
  ((word x).length < (word m).length → (p+(word x).length)%2=0 →
    (word m).getD (word x).length 0 ≠ 0)

open Classical in
def blockers (m p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 m).filter (SameTest p m)

def phase (k : ℕ) := cut k%2
def stock (k : ℕ) := (terms k).toFinset
def debt (m : ℕ) (P : Finset ℕ) (k : ℕ) :=
  (WindowBudget.pool P (blockers m) (stock k)).card

theorem blocker_iff {m p x : ℕ} :
    x ∈ blockers m p ↔ 0 < x ∧ x < m ∧ SameTest p m x := by
  classical
  simp only [blockers,Finset.mem_filter,Finset.mem_Ico,and_assoc]
  rfl

theorem chance_fit {m k : ℕ} (slot : Chance m k) : Fits (stream k) m :=
  (slot_iff (good k).1.2.2 slot.1).mpr slot.2

theorem profile_exact {m k x : ℕ} (slot : Chance m k) (lt : x ≤ m) :
    Fits (stream k) x ↔ SameTest (phase k) m x := by
  have len : (word x).length ≤ (word m).length :=
    le_of_not_gt (fun h => lt.not_gt (shorter h))
  rw [slot_iff (s:=stream k) (good k).1.2.2 (len.trans_lt slot.1)]
  obtain ⟨_,align,g⟩ := slot
  unfold phase cut
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro j hj hjp
      exact (a j hj (by omega)).trans (align j (hj.trans_le len) (by omega)).symm
    · intro l e
      rw [align _ l (by omega)]
      exact b (by omega)
  · rintro ⟨a,b⟩
    constructor
    · intro j hj hjp
      exact (a j hj (by omega)).trans (align j (hj.trans_le len) hjp)
    · intro e
      rcases len.eq_or_lt with eq|sl
      · rw [eq] at e ⊢;exact g e
      · exact (align _ sl e) ▸ b sl (by omega)

/-- Exact overlap of the two profiles. The shorter word must be a prefix
ending just before a nonzero digit. -/
theorem shared_iff {m x : ℕ} :
    x ∈ blockers m 0 ∩ blockers m 1 ↔
      0 < x ∧ (word x).length < (word m).length ∧
      (∀ j < (word x).length, (word x).getD j 0 = (word m).getD j 0) ∧
      (word m).getD (word x).length 0 ≠ 0 := by
  rw [Finset.mem_inter,blocker_iff,blocker_iff]
  constructor
  · rintro ⟨⟨pos,lt,a,b⟩,_,_,c,d⟩
    have e (j) (hj : j < (word x).length) :
        (word x).getD j 0 = (word m).getD j 0 := by
      by_cases p : j%2=0
      · exact a _ hj (by omega)
      exact c _ hj (by omega)
    have sl : (word x).length < (word m).length := by
      by_contra! big
      have eq : (word x).length = (word m).length :=
        le_antisymm (le_of_not_gt (fun h => lt.asymm (shorter h))) big
      have he : word x = word m := by
        apply List.ext_getElem eq
        intro j hx hm
        rw [←List.getD_eq_getElem _ 0 hx,←List.getD_eq_getElem _ 0 hm,e _ hx]
      have val := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) he
      simp only [word,List.reverse_reverse,Nat.ofDigits_digits] at val
      exact lt.ne val
    refine ⟨pos,sl,e,?_⟩
    by_cases p : (word x).length%2=0
    · exact b sl (by omega)
    exact d sl (by omega)
  · rintro ⟨pos,sl,e,g⟩
    exact ⟨⟨pos,shorter sl,fun j hj _ => e j hj,fun _ _ => g⟩,
           ⟨pos,shorter sl,fun j hj _ => e j hj,fun _ _ => g⟩⟩

theorem choice_iff {m k : ℕ} (hm : 0 < m) (slot : Chance m k) :
    a (k+1) = m ↔ m ∉ stock k ∧ blockers m (phase k) ⊆ stock k := by
  have fresh : Fresh (terms k) (a (k+1)) := (step k).1
  constructor
  · rintro eq
    refine ⟨?_,?_⟩
    · simpa only [stock,List.mem_toFinset,eq] using fresh.2.1
    intro x hx
    obtain ⟨hp,lt,b⟩ := blocker_iff.mp hx
    exact List.mem_toFinset.mpr (earlier hp ((profile_exact slot lt.le).mpr b) (by omega))
  · rintro ⟨new,done⟩
    have le : a (k+1) ≤ m := (step k).2 (show Fresh _ _ from
      ⟨hm,fun h => new (List.mem_toFinset.mpr h),chance_fit slot⟩)
    rcases le.eq_or_lt with e|e
    · exact e
    · exact False.elim (fresh.2.1 (List.mem_toFinset.mp (done (blocker_iff.mpr
        ⟨fresh.1,e,(profile_exact slot le).mp fresh.2.2⟩))))
end
end Suffix303
#print axioms Suffix303.shared_iff
#print axioms Suffix303.choice_iff

namespace Suffix303

theorem stock_mono {i k : ℕ} (ik : i ≤ k) : stock i ⊆ stock k := by
  induction k,ik using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih =>
    intro x hx
    have h := List.mem_toFinset.mp (ih hx)
    apply List.mem_toFinset.mpr
    rw [terms]
    exact List.mem_append_left _ h

theorem spend (k : ℕ) : a (k+1) ∈ stock (k+1) := by
  apply List.mem_toFinset.mpr
  rw [unroll k,terms]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem fresh_stock (k : ℕ) : a (k+1) ∉ stock k :=
  fun h => (step k).1.2.1 (List.mem_toFinset.mp h)

theorem distinct_picks : Function.Injective (fun k : ℕ => a (k+1)) := by
  intro i j e
  change a (i+1) = a (j+1) at e
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (fresh_stock j (e ▸ stock_mono (show i+1 ≤ j from h) (spend i)))
  · exact h
  · exact False.elim (fresh_stock i (e.symm ▸ stock_mono (show j+1 ≤ i from h) (spend j)))

/-- If the target is still fresh, every miss is spent on the fixed
phase-dependent list, and nothing outside those two lists is needed. -/
theorem miss_spends {m k : ℕ} (hm : 0 < m) (slot : Chance m k)
    (fresh : m ∉ stock k) :
    a (k+1) = m ∨ a (k+1) ∈ blockers m (phase k) := by
  have le : a (k+1) ≤ m := (step k).2 (show Fresh _ _ from
    ⟨hm,fun h => fresh (List.mem_toFinset.mpr h),chance_fit slot⟩)
  exact le.eq_or_lt.imp_right (fun h =>
    blocker_iff.mpr ⟨(step k).1.1,h,(profile_exact slot le).mp (step k).1.2.2⟩)

theorem drop_on_miss {m k : ℕ} {P : Finset ℕ} (hm : 0 < m)
    (slot : Chance m k) (tag : phase k ∈ P) (fresh : m ∉ stock k)
    (miss : a (k+1) ≠ m) : debt m P (k+1) < debt m P k :=
  WindowBudget.decrease tag ((miss_spends hm slot fresh).resolve_left miss)
    (fresh_stock k) (spend k) (stock_mono (by omega))

/-- Finite, checkable sufficient condition. Use a singleton label, both
labels or just the labels actually seen. The stock is frozen at B. -/
theorem budget_forces {m B N : ℕ} {P C : Finset ℕ} (hm : 0 < m)
    (slots : ∀ k ∈ C, B ≤ k ∧ k < N ∧ phase k ∈ P ∧ Chance m k)
    (large : debt m P B < C.card) : m ∈ stock N := by
  refine WindowBudget.force (f:=fun k => a (k+1)) (label:=phase) (allowed:=blockers m)
    (used:=stock) (labels:=P) (B:=B) (cuts:=C) distinct_picks ?_ ?_ ?_ ?_ large
  · exact fun k h mem => fresh_stock k (stock_mono h mem)
  · exact fun k h => stock_mono h
  · exact fun k h => stock_mono (show k+1 ≤ N from h) (spend k)
  · intro k hk
    obtain ⟨lo,hi,t,g⟩ := slots k hk
    exact ⟨lo,hi,t,miss_spends hm g⟩

theorem stock_occurs {m N : ℕ} (h : m ∈ stock N) : ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h)
  have lt := hi
  rw [terms_length] at lt
  refine ⟨i+1,by omega,?_⟩
  rw [←terms_getD_eq_a (N:=N) (by omega) (by omega),Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hi,e]

/-- In particular the least missing positive integer needs only a single
actual opportunity once all lower entries in its profile have gone. -/
theorem least_hit {m k : ℕ} (hm : 0 < m) (slot : Chance m k)
    (mex : IsLeast {x | 0 < x ∧ x ∉ stock k} m) : a (k+1) = m := by
  apply (choice_iff hm slot).mpr
  refine ⟨mex.1.2,?_⟩
  intro x hx
  obtain ⟨p,l,_⟩ := blocker_iff.mp hx
  by_contra miss
  exact l.not_ge (mex.2 ⟨p,miss⟩)

/-- The overlap consists of proper guarded prefixes, charged once. -/
theorem joint_price (m B : ℕ) :
    debt m {0,1} B + ((blockers m 0 ∩ blockers m 1) \ stock B).card =
      debt m {0} B + debt m {1} B := by
  have h := Finset.card_union_add_card_inter (blockers m 0 \ stock B) (blockers m 1 \ stock B)
  have union : (blockers m 0 \ stock B) ∪ (blockers m 1 \ stock B) =
      (blockers m 0 ∪ blockers m 1) \ stock B := by ext; simp; tauto
  have inter : (blockers m 0 \ stock B) ∩ (blockers m 1 \ stock B) =
      (blockers m 0 ∩ blockers m 1) \ stock B := by ext; simp; tauto
  rw [union,inter] at h
  simpa [debt,WindowBudget.pool] using h
end Suffix303
#print axioms Suffix303.drop_on_miss
#print axioms Suffix303.budget_forces
#print axioms Suffix303.least_hit
#print axioms Suffix303.joint_price
