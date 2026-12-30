import RunCuts

/-!
An interior cut for every long positive group. No monotonicity and no
constraint on the largest term are needed. Liuning Peng with OpenAI Codex.
-/
namespace RunCuts
open Finset PositiveBlocks
variable {g r n c : ℕ} {A B : Bag}

def Filled (g : ℕ) (A : Bag) : Prop :=
  ∀ t, t≤A.sum → ∃ U V : Bag, A=U+V ∧ t≤U.sum ∧ U.sum≤t+g

lemma Filled.insert {x : ℕ} (h : Filled g A) (le : x≤A.sum+g+1) :
    Filled g (x ::ₘ A) := by
  intro t ht
  by_cases low : t≤A.sum
  · obtain ⟨U,V,e,s⟩ := h t low
    exact ⟨U,x ::ₘ V,by rw [e,Multiset.add_cons],s⟩
  by_cases tx : t≤x
  · exact ⟨{x},A,by rw [Multiset.singleton_add],by simp only [Multiset.sum_singleton];omega⟩
  rw [Multiset.sum_cons] at ht
  obtain ⟨U,V,e,s⟩ := h (t-x) (by omega)
  exact ⟨x ::ₘ U,V,by rw [e,Multiset.cons_add],by rw [Multiset.sum_cons];omega⟩

lemma min_sum (r : ℕ) (A : Bag) (hr : ∀ i ∈ A, r≤i) : r*A.card ≤ A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    have := hr x (by simp)
    have := ih (fun i hi => hr i (by simp [hi]))
    rw [Multiset.card_cons,Multiset.sum_cons,Nat.mul_succ];omega

private lemma grow (A B : Bag) (fa : Filled g A) (pos : ∀ v ∈ A+B, 1≤v)
    (size : r<A.card+B.card) (wt : A.sum+B.sum=2*r+g) :
    ∃ X Y : Bag, A+B=X+Y ∧ r≤X.sum ∧ r≤Y.sum := by
  induction B using Multiset.strongInductionOn generalizing A with
  | _ B ih =>
    by_cases full : r≤A.sum
    · obtain ⟨X,U,e,z⟩ := fa r full
      rw [e,Multiset.sum_add] at wt
      exact ⟨X,U+B,by rw [e,add_assoc],z.1,by rw [Multiset.sum_add];omega⟩
    have ex : ∃ x ∈ B, x≤A.sum+g+1 := by
      by_contra! miss
      have pa := (row_length A (fun v hv => pos v (by simp [hv]))).1
      have large := min_sum (A.sum+g+2) B (fun i hi => by have := miss i hi;omega)
      rw [Nat.add_mul] at large
      have enough := Nat.mul_le_mul_left (A.sum+g) (show 1≤B.card by omega)
      rw [mul_one] at enough;omega
    obtain ⟨x,hx,small⟩ := ex
    obtain ⟨U,e⟩ := Multiset.exists_cons_of_mem hx
    rw [e,Multiset.add_cons,← Multiset.cons_add] at pos ⊢
    rw [e,Multiset.card_cons] at size
    rw [e,Multiset.sum_cons] at wt
    exact ih U (by rw [e];exact Multiset.lt_cons_self _ _) _ (fa.insert small) pos
      (by rw [Multiset.card_cons];omega) (by rw [Multiset.sum_cons];omega)

theorem inner_split (pos : ∀ v ∈ A, 1≤v) (long : r<A.card) (mid : 2*r≤A.sum) :
    ∃ X Y : Bag, A=X+Y ∧ r≤X.sum ∧ r≤Y.sum := by
  have empty : Filled (A.sum-2*r) 0 := by
    intro t ht
    exact ⟨0,0,by simp,ht,Nat.zero_le _⟩
  have h := grow (r:=r) 0 A empty (by simpa using pos) (by simpa using long) (by simp;omega)
  rwa [zero_add] at h

lemma trim (pos : ∀ v ∈ A, 1≤v) (enough : r≤A.sum) :
    ∃ U V : Bag, A=U+V ∧ r≤U.sum ∧ U.card≤r := by
  by_cases small : A.card≤r
  · exact ⟨A,0,by simp,enough,small⟩
  let U := (↑(A.toList.take r) : Bag)
  let V := (↑(A.toList.drop r) : Bag)
  have e : A=U+V := by
    unfold U V
    rw [Multiset.coe_add,List.take_append_drop,Multiset.coe_toList]
  have nr : U.card=r := by simp [U,List.length_take,min_eq_left (by omega : r≤A.card)]
  have le := (row_length U fun v hv => pos v (by rw [e];simp [hv])).1
  exact ⟨U,V,e,by omega,nr.le⟩

theorem guards (pos : ∀ v ∈ A, 1≤v) (long : r<A.card) (mid : 2*r≤A.sum) :
    ∃ U W M : Bag, A=U+M+W ∧ r≤U.sum ∧ U.card≤r ∧ r≤W.sum ∧ W.card≤r ∧
      (∀ v ∈ M, 1≤v) := by
  obtain ⟨X,Y,e,x,y⟩ := inner_split pos long mid
  obtain ⟨U,T,u,a,b⟩ := trim (A:=X) (fun v hv => pos v (by rw [e];simp [hv])) x
  obtain ⟨W,Z,w,d,f⟩ := trim (A:=Y) (fun v hv => pos v (by rw [e];simp [hv])) y
  refine ⟨U,W,T+Z,by rw [e,u,w];ac_rfl,a,b,d,f,?_⟩
  intro v hv;exact pos v (by rw [e,u,w];simp at hv ⊢;tauto)
end RunCuts
