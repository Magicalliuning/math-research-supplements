import Ordered

/-!
# A kernel-checkable finite trace for A301743
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The checker verifies each pre-decision window, the spent proper
prefixes, and the freshness of the actual choice.
-/

namespace Sum301.Trace
open OMA.S_oeis_a301743 Crossings

structure State where
  stock : List ℕ
  prev : ℕ
  lag : List ℕ
  total : ℕ

def TrueAt (a : ℕ → ℕ) (n : ℕ) (s : State) : Prop :=
  11 ≤ n ∧ s.prev = a n ∧
  (∀ y, y ∈ s.stock ↔ ∃ i ≤ n, a i = y) ∧
  digitStr (sums a) n = digitStr a (n+1) ++ s.lag ∧
  (digitStr a (n+1)).length = s.total

def ready (s : State) (x : ℕ) : Bool :=
  let w := D x
  decide (0 < x) && !(s.stock.contains x) &&
    (s.lag.take w.length == w) &&
    (s.lag.getD w.length 0 != 0) &&
    (List.range w.length).all (fun i =>
      (i == 0) || (w.getD i 0 == 0) || s.stock.contains (V (w.take i)))

def advance (s : State) (x : ℕ) : State :=
  ⟨x :: s.stock, x, s.lag.drop (D x).length ++ D (s.prev+x), s.total + (D x).length⟩

def follow (s : State) : List ℕ → Option State
  | [] => some s
  | x::xs => if ready s x then follow (advance s x) xs else none

theorem correct {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ} {s : State}
    (truth : TrueAt a n s) {x : ℕ} (ok : ready s x = true) :
    a (n+1) = x ∧ TrueAt a (n+1) (advance s x) := by
  classical
  obtain ⟨hn,hp,stock,lag,ht⟩ := truth
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq,bne_iff_ne,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨hx,fresh⟩,head⟩,guard⟩,paid⟩ := ok
  have decomp : D x ++ s.lag.drop (D x).length = s.lag := by
    simpa only [head] using List.take_append_drop (D x).length s.lag
  have before : Inventory.Before a (n+1) x := by
    have guard' := guard
    rw [←decomp,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self] at guard'
    have eq := decomp
    cases h : s.lag.drop (D x).length with
    | nil => simp [h] at guard'
    | cons d v =>
      rw [h] at eq guard'
      refine ⟨d,v,guard',?_⟩
      rw [Nat.add_sub_cancel,lag,←eq,List.append_assoc]
  have chose : a (n+1) = x := by
    apply (Inventory.prechoice_exact ha (by omega) hx before).mpr
    constructor
    · intro i hi e
      have hnmem : x ∉ s.stock := by simpa using fresh
      exact hnmem ((stock _).mpr ⟨i,by omega,e⟩)
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hblock,free⟩ := Inventory.mem_left.mp hy
    obtain ⟨range,hproper⟩ := Finset.mem_filter.mp hblock
    have lt := Inventory.proper_short hproper
    obtain ⟨d,u,hd,eq⟩ := hproper
    have p := paid (D y).length (List.mem_range.mpr lt)
    have pos : 0 < y := (Finset.mem_Ico.mp range).1
    obtain ⟨e,t,hD,_⟩ := starts pos
    have nz : (D y).length ≠ 0 := by rw [hD,List.length_cons];omega
    rw [eq,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,List.take_left,eval_digits] at p
    have mem : y ∈ s.stock := by simpa [nz,hd,List.getD] using p
    obtain ⟨i,hi,e⟩ := (stock _).mp mem
    exact free i (by omega) e
  refine ⟨chose,by omega,chose.symm,?_,?_,?_⟩
  · intro y
    change y ∈ x :: s.stock ↔ _
    rw [List.mem_cons,stock]
    constructor
    · rintro (rfl|⟨i,h,e⟩)
      · exact ⟨n+1,le_rfl,chose⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,h,e⟩
      rcases h.eq_or_lt with h|h
      · subst i;exact Or.inl (e.symm.trans chose)
      · exact Or.inr ⟨i,by omega,e⟩
  · change digitStr (sums a) (n+1) = digitStr a (n+1+1) ++
      (s.lag.drop (D x).length ++ D (s.prev+x))
    rw [step (sums a) n,step a (n+1),lag,hp,show sums a n=a n+a (n+1) by rfl,chose]
    rw [List.append_assoc,List.append_assoc,←List.append_assoc (D x),decomp]
  · change (digitStr a (n+1+1)).length = s.total + (D x).length
    rw [step a (n+1),List.length_append,chose,ht]

theorem run_correct {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {n : ℕ} {s u : State} {xs : List ℕ} (hs : TrueAt a n s) (hr : follow s xs = some u) :
    TrueAt a (n+xs.length) u := by
  induction xs generalizing s n with
  | nil => simp only [follow,Option.some.injEq] at hr;subst u;exact hs
  | cons x xs ih =>
    rw [follow] at hr
    split at hr
    · rename_i h
      rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm]
      exact ih (correct ha hs h).2 hr
    · contradiction

end Sum301.Trace
