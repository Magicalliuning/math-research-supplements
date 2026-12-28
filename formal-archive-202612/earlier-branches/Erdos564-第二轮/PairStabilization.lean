import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole

/-! A finite Erdős–Rado selection. Every pair reads one colour on all
later points. The auxiliary set A consists of already chosen points. -/

namespace PairStabilization
open Finset Function
variable {V : Type*}

theorem extend (K : V → V → V → Bool) (n : ℕ) (X A : Finset V)
    (dis : Disjoint A X) (large : 2^((A.card+n)*n) ≤ X.card) :
    ∃ f : Fin n → V, Injective f ∧ (∀ i, f i ∈ X) ∧
      (∀ a ∈ A, ∀ i j k, i < j → i < k → K a (f i) (f j) = K a (f i) (f k)) ∧
      ∀ i j k l, i < j → j < k → j < l →
        K (f i) (f j) (f k) = K (f i) (f j) (f l) := by
  classical
  induction n generalizing X A with
  | zero =>
    refine ⟨Fin.elim0,?_,?_,?_,?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro _ _ i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) large)
    have na : x ∉ A := fun h => disjoint_left.mp dis h hx
    let colour : V → A → Bool := fun y a => K a x y
    let t := 2^(((insert x A).card+n)*n)
    have size : (univ : Finset (A → Bool)).card * t ≤ (X.erase x).card := by
      rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_erase_of_mem hx]
      unfold t
      rw [card_insert_of_notMem na, ← pow_add]
      have exp : A.card + (A.card+1+n)*n < (A.card+(n+1))*(n+1) := by nlinarith
      have more := Nat.pow_lt_pow_right (a := 2) (by decide) exp
      omega
    obtain ⟨c,_,room⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := X.erase x) (t := univ) (f := colour) (n := t)
      (fun _ _ => mem_univ _) univ_nonempty size
    let Y := (X.erase x).filter (fun y => colour y = c)
    have data {y} (hy : y ∈ Y) : y ≠ x ∧ y ∈ X ∧ colour y = c := by
      obtain ⟨h,hc⟩ := mem_filter.mp hy
      exact ⟨(mem_erase.mp h).1,(mem_erase.mp h).2,hc⟩
    have sep : Disjoint (insert x A) Y := by
      apply disjoint_left.mpr
      intro y ha hy
      rcases mem_insert.mp ha with e | a
      · exact (data hy).1 e
      · exact disjoint_left.mp dis a (data hy).2.1
    obtain ⟨f,inj,mem,earlier,later⟩ := ih Y (insert x A) sep room
    let g : Fin (n+1) → V := Fin.cons x f
    have head : g 0 = x := Fin.cons_zero ..
    have tail (i : Fin n) : g i.succ = f i := Fin.cons_succ ..
    have same (a) (ha : a ∈ A) (i : Fin n) : K a x (f i) = c ⟨a,ha⟩ :=
      congrFun (data (mem i)).2.2 ⟨a,ha⟩
    refine ⟨g,?_,?_,?_,?_⟩
    · intro i j eq
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · rw [head,tail] at eq
        exact ((data (mem _)).1 eq.symm).elim
      · rw [head,tail] at eq
        exact ((data (mem _)).1 eq).elim
      · rw [tail,tail] at eq
        exact congrArg Fin.succ (inj eq)
    · intro i
      cases i using Fin.cases
      · rwa [head]
      · rw [tail]
        exact (data (mem _)).2.1
    · intro a ha i j k ij ik
      cases j using Fin.cases
      · exact (Fin.not_lt_zero _ ij).elim
      cases k using Fin.cases
      · exact (Fin.not_lt_zero _ ik).elim
      rw [tail,tail]
      cases i using Fin.cases
      · rw [head,same a ha,same a ha]
      · rw [tail]
        exact earlier a (mem_insert_of_mem ha) _ _ _
          (Fin.succ_lt_succ_iff.mp ij) (Fin.succ_lt_succ_iff.mp ik)
    · intro i j k l ij jk jl
      cases j using Fin.cases
      · exact (Fin.not_lt_zero _ ij).elim
      cases k using Fin.cases
      · exact (Fin.not_lt_zero _ jk).elim
      cases l using Fin.cases
      · exact (Fin.not_lt_zero _ jl).elim
      rw [tail,tail,tail]
      cases i using Fin.cases
      · rw [head]
        exact earlier x (mem_insert_self _ _) _ _ _
          (Fin.succ_lt_succ_iff.mp jk) (Fin.succ_lt_succ_iff.mp jl)
      · rw [tail]
        exact later _ _ _ _ (Fin.succ_lt_succ_iff.mp ij)
          (Fin.succ_lt_succ_iff.mp jk) (Fin.succ_lt_succ_iff.mp jl)

theorem canonical (K : V → V → V → Bool) (n : ℕ) (X : Finset V)
    (large : 2^(n*n) ≤ X.card) :
    ∃ f : Fin n → V, Injective f ∧ (∀ i, f i ∈ X) ∧
      ∃ e : Fin n → Fin n → Bool, ∀ i j k, i < j → j < k →
        K (f i) (f j) (f k) = e i j := by
  classical
  obtain ⟨f,inj,mem,_,stable⟩ := extend K n X ∅ (by simp) (by simpa using large)
  have existsBit (i j : Fin n) : ∃ b, ∀ k, i < j → j < k → K (f i) (f j) (f k) = b := by
    by_cases ex : ∃ l, j < l
    · obtain ⟨l,hl⟩ := ex
      exact ⟨K (f i) (f j) (f l),fun k ij jk => stable i j k l ij jk hl⟩
    · exact ⟨false,fun k _ jk => (ex ⟨k,jk⟩).elim⟩
  choose e he using existsBit
  exact ⟨f,inj,mem,e,he⟩

#print axioms extend
#print axioms canonical
end PairStabilization
