import BabaiSeressMatchingPaths

/-!
# 不放回抽取交替路上的边

记录前 `s` 条边后，在对合中至多还有 `m-2s` 个可作下一条边起点的
支撑点。连接条件则确定下一条边的起点，只需在剩余点中指定终点。
-/

namespace BabaiSeressMatchingCounts

open Equiv Equiv.Perm Finset Function BabaiSeressMatchingPaths
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

private def includeIndex {s : ℕ} : (Fin s ⊕ Fin s) ↪ (Fin (s+1) ⊕ Fin (s+1)) where
  toFun := Sum.map Fin.castSucc Fin.castSucc
  inj' := Sum.map_injective.mpr ⟨Fin.castSucc_injective _,Fin.castSucc_injective _⟩

private def dropLast {s : ℕ} (v : Tuple (s+1) X) : Tuple s X := includeIndex.trans v

private def used {s : ℕ} (u : Tuple s X) : Finset X := univ.map u

omit [Fintype X] [DecidableEq X] in
private theorem used_card {s : ℕ} (u : Tuple s X) : (used u).card=2*s := by
  simp [used,two_mul]

omit [Fintype X] [DecidableEq X] in
private theorem last_fresh {s : ℕ} (v : Tuple (s+1) X) (i : Fin (s+1) ⊕ Fin (s+1))
    (last : i=Sum.inl (Fin.last s) ∨ i=Sum.inr (Fin.last s)) : v i ∉ used (dropLast v) := by
  rintro hv
  obtain ⟨j,_,eq⟩ := mem_map.mp hv
  have h : includeIndex j=i := v.injective eq
  rcases j with j|j <;> rcases last with rfl|rfl <;> simp [includeIndex] at h

omit [Fintype X] [DecidableEq X] in
private theorem ext_last {s : ℕ} {v w : Tuple (s+1) X} (eq : dropLast v=dropLast w)
    (left : v (.inl (Fin.last s))=w (.inl (Fin.last s)))
    (right : v (.inr (Fin.last s))=w (.inr (Fin.last s))) : v=w := by
  ext (i|i)
  · exact Fin.lastCases left (fun j => DFunLike.congr_fun eq (.inl j)) i
  · exact Fin.lastCases right (fun j => DFunLike.congr_fun eq (.inr j)) i

private theorem fiber_bound {I J : Type*} [DecidableEq J] {A : Finset I} {B : Finset J}
    (f : I → J) (maps : ∀ v ∈ A, f v ∈ B) {d : ℕ}
    (bound : ∀ u ∈ B, (A.filter fun v => f v=u).card≤d) : A.card≤B.card*d := by
  classical
  calc
    _ = ∑ u ∈ B, (A.filter fun v => f v=u).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _u ∈ B, d := sum_le_sum bound
    _ = _ := by simp

theorem edge_step (b : Perm X) (inv : b*b=1) (s : ℕ) :
    (edges b (s+1)).card ≤ (edges b s).card*(b.support.card-2*s) := by
  classical
  apply fiber_bound (A := edges b (s+1)) (B := edges b s) dropLast (fun v hv => mem_filter.mpr ⟨mem_univ _,fun i =>
    (mem_filter.mp hv).2 i.castSucc⟩)
  intro u hu
  have edge := (mem_filter.mp hu).2
  have back (x : X) : b (b x)=x := congrArg (fun p : Perm X => p x) inv
  have usedSub : used u⊆b.support := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    apply Perm.mem_support.mpr
    rcases i with j|j
    · rw [edge]; exact u.injective.ne (by simp)
    · rw [← edge,back,edge]; exact u.injective.ne (by simp)
  let next (v : Tuple (s+1) X) := v (.inl (Fin.last s))
  have up := card_le_card_of_injOn (s := (edges b (s+1)).filter fun v => dropLast v=u)
    (t := b.support \ used u) next (by
      intro v hv
      obtain ⟨ev,pre⟩ := mem_filter.mp hv
      exact mem_sdiff.mpr ⟨Perm.mem_support.mpr (by
        dsimp [next]; rw [(mem_filter.mp ev).2]; exact v.injective.ne (by simp)),
        pre ▸ last_fresh v _ (Or.inl rfl)⟩) (by
      intro v hv w hw l
      obtain ⟨ev,pv⟩ := mem_filter.mp hv
      obtain ⟨ew,pw⟩ := mem_filter.mp hw
      exact ext_last (pv.trans pw.symm) l
        (((mem_filter.mp ev).2 _).symm.trans ((congrArg b l).trans ((mem_filter.mp ew).2 _))))
  simpa only [card_sdiff_of_subset usedSub,used_card] using up

theorem link_step (a : Perm X) {s : ℕ} (pos : 0<s) :
    (links a (s+1)).card ≤ (links a s).card*(Fintype.card X-(2*s+1)) := by
  classical
  apply fiber_bound (A := links a (s+1)) (B := links a s) dropLast (fun v hv => mem_filter.mpr ⟨mem_univ _,fun i j h =>
    (mem_filter.mp hv).2 i.castSucc j.castSucc h⟩)
  intro u _
  let j : Fin s := ⟨s-1,by omega⟩
  let x := a (u (.inr j))
  let A := (links a (s+1)).filter fun v => dropLast v=u
  have left (v) (hv : v ∈ A) : v (.inl (Fin.last s))=x := by
    obtain ⟨ev,pre⟩ := mem_filter.mp hv
    have step := (mem_filter.mp ev).2 j.castSucc (Fin.last s) (by
      change s-1+1=s; omega)
    exact step.symm.trans (congrArg a (DFunLike.congr_fun pre (.inr j)))
  by_cases empty : A.Nonempty
  · obtain ⟨v,hv⟩ := empty
    have fresh := last_fresh v _ (Or.inl rfl)
    rw [left v hv,(mem_filter.mp hv).2] at fresh
    let next (w : Tuple (s+1) X) := w (.inr (Fin.last s))
    have up := card_le_card_of_injOn (s := A) (t := (insert x (used u))ᶜ) next (by
      intro w hw
      apply mem_compl.mpr
      rw [mem_insert,not_or]
      exact ⟨(left w hw) ▸ (show next w≠w (.inl (Fin.last s)) from w.injective.ne (by simp)),
        (mem_filter.mp hw).2 ▸ last_fresh w _ (Or.inr rfl)⟩) (by
      intro w hw v hv eq
      exact ext_last ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)
        ((left w hw).trans (left v hv).symm) eq)
    simpa only [card_compl,card_insert_of_notMem fresh,used_card] using up
  · change A.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp empty]

theorem path_pair_count (a b : Perm X) (inv : b*b=1) {s : ℕ} (pos : 0<s)
    (room : 2*s≤Fintype.card X) :
    (Fintype.card X)^s*(edges b s).card*(links a s).card ≤
      (Fintype.card X).descFactorial (2*s)*Fintype.card X*b.support.card^s := by
  let n := Fintype.card X
  let m := b.support.card
  have mn : m≤n := card_le_univ _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  clear pos
  induction j with
  | zero =>
    have es : (edges b 1).card ≤ m := by simpa using edges_card b 1
    have ls : (links a 1).card≤n.descFactorial 2 := by
      simpa [Tuple,Fintype.card_embedding_eq,n] using (card_le_univ (links a 1))
    calc
      _ ≤ n^1*m*n.descFactorial 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ es) ls
      _ = _ := by simp [n,m]; ring
  | succ j ih =>
    let s := j+1
    change 2*(s+1)≤n at room
    have prev := ih (by change 2*s≤n; omega)
    change n^s*(edges b s).card*(links a s).card ≤ n.descFactorial (2*s)*n*m^s at prev
    have ratio : n*(m-2*s) ≤ (n-2*s)*m := by
      by_cases h : m≤2*s
      · simp [Nat.sub_eq_zero_of_le h]
      · have hm : m-2*s+2*s=m := by omega
        have hn : n-2*s+2*s=n := by omega
        nlinarith only [congrArg (n*·) hm,congrArg (·*m) hn,Nat.mul_le_mul_left (2*s) mn]
    have step := Nat.mul_le_mul (edge_step b inv s) (link_step a (s := s) (by dsimp [s]; omega))
    have desc : n.descFactorial (2*(s+1))=(n-(2*s+1))*(n-2*s)*n.descFactorial (2*s) := by
      rw [show 2*(s+1)=2*s+1+1 by omega,Nat.descFactorial_succ,Nat.descFactorial_succ,mul_assoc]
    change n^(s+1)*(edges b (s+1)).card*(links a (s+1)).card ≤ n.descFactorial (2*(s+1))*n*m^(s+1)
    calc
      _ ≤ n^(s+1)*(((edges b s).card*(m-2*s))*((links a s).card*(n-(2*s+1)))) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ step
      _ = (n^s*(edges b s).card*(links a s).card)*(n*(m-2*s))*(n-(2*s+1)) := by
        rw [pow_succ]; ring
      _ ≤ (n.descFactorial (2*s)*n*m^s)*((n-2*s)*m)*(n-(2*s+1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul prev ratio)
      _ = _ := by rw [desc,pow_succ]; ring

end BabaiSeressMatchingCounts

#print axioms BabaiSeressMatchingCounts.path_pair_count
