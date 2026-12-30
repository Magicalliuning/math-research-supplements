import PairReserves

/-!
# Two disjoint subbags per row for exact weight transfers

Liuning Peng with OpenAI Codex. This extends the two-row correction
argument in CyclicRows.lean. The two subbags may be different in every
row. There is no positivity or monotonicity condition on the counts.
-/

namespace ExchangeBank
open Finset OMA.S_finance_monotone_count_vector_blocks
abbrev Bag := Multiset ℕ
abbrev Pool := Multiset Bag
variable {n m c K b k : ℕ} {A B : Bag}

/-- A packet of exactly k entries can have any weight in [b,b+K]. -/
def Flex (k b K : ℕ) (A : Bag) : Prop :=
  ∀ d, d ≤ K → ∃ P Q : Bag, A = P+Q ∧ P.card = k ∧ P.sum = b+d

lemma Flex.add (h : Flex k b K A) (B : Bag) : Flex k b K (A+B) := by
  intro d hd
  obtain ⟨P,Q,e,num,wt⟩ := h d hd
  exact ⟨P,Q+B,by rw [e,add_assoc],num,wt⟩

structure Near (n c K : ℕ) (A : Bag) : Prop where
  size : A.card = n
  low : c ≤ A.sum+K
  high : A.sum ≤ c+K

structure Live (n c K k b : ℕ) (A : Bag) : Prop extends Near n c K A where
  one : Flex k b K A

structure Fresh (n c K k b : ℕ) (A : Bag) : Prop extends Near n c K A where
  two : ∃ X Y : Bag, A = X+Y ∧ Flex k b K X ∧ Flex k b K Y

lemma Fresh.live (a : Fresh n c K k b A) : Live n c K k b A := by
  obtain ⟨X,Y,e,h,_⟩ := a.two
  exact ⟨a.toNear, e.symm ▸ h.add Y⟩

/-- The packet sent by A has weight b+(sum A−c) and the one received
has weight b+(c−sum A), with truncated subtractions. The second bank
at B stays untouched. -/
lemma handoff (a : Live n c K k b A) (z : Fresh n c K k b B)
    (cross : (A.sum ≤ c ∧ c ≤ B.sum) ∨ (B.sum ≤ c ∧ c ≤ A.sum) ∨ A.sum=c) :
    ∃ U V : Bag, U+V=A+B ∧ U.card=n ∧ U.sum=c ∧ Live n c K k b V := by
  have al := a.low
  have ah := a.high
  have bl := z.low
  have bh := z.high
  have ca := a.size
  have cb := z.size
  obtain ⟨X,Y,e,f,g⟩ := z.two
  obtain ⟨P,H,pa,pc,pw⟩ := a.one (A.sum-c) (by omega)
  obtain ⟨Q,J,qx,qc,qw⟩ := f (c-A.sum) (by omega)
  have eq : B=Q+J+Y := by rw [e,qx]
  have ea := congrArg Multiset.sum pa
  have eb := congrArg Multiset.sum eq
  rw [Multiset.sum_add] at ea
  rw [Multiset.sum_add,Multiset.sum_add] at eb
  rw [pa,Multiset.card_add] at ca
  rw [eq,Multiset.card_add,Multiset.card_add] at cb
  refine ⟨Q+H,Y+(P+J),?_,?_,?_,⟨⟨?_,?_,?_⟩,g.add _⟩⟩
  · rw [eq,pa]; ac_rfl
  · rw [Multiset.card_add];omega
  · rw [Multiset.sum_add];omega
  · rw [Multiset.card_add,Multiset.card_add];omega
  · rw [Multiset.sum_add,Multiset.sum_add];omega
  · rw [Multiset.sum_add,Multiset.sum_add];omega

variable {X : Pool}

private lemma opposite (many : 1≤X.card) (tot : A.sum+X.sum.sum=c*(X.card+1)) :
    ∃ B ∈ X, (A.sum≤c ∧ c≤B.sum) ∨ (B.sum≤c ∧ c≤A.sum) ∨ A.sum=c := by
  by_contra! bad
  have up : ∀ P : Pool, (∀ B ∈ P, B.sum≤c) → P.sum.sum ≤ c*P.card := by
    intro P
    induction P using Multiset.induction_on with
    | empty => simp
    | cons B P ih =>
      intro h
      have := h B (by simp)
      have := ih (fun Y hy => h Y (by simp [hy]))
      rw [Multiset.sum_cons,Multiset.sum_add,Multiset.card_cons,Nat.mul_succ]
      omega
  have low : ∀ P : Pool, (∀ B ∈ P, c≤B.sum) → c*P.card ≤ P.sum.sum := by
    intro P
    induction P using Multiset.induction_on with
    | empty => simp
    | cons B P ih =>
      intro h
      have := h B (by simp)
      have := ih (fun Y hy => h Y (by simp [hy]))
      rw [Multiset.sum_cons,Multiset.sum_add,Multiset.card_cons,Nat.mul_succ]
      omega
  rw [Nat.mul_succ] at tot
  obtain ⟨Y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp many
  have := bad Y hy
  rcases lt_trichotomy A.sum c with lt|eq|gt
  · have := up X (fun B hb => by have := bad B hb;omega)
    omega
  · omega
  · have := low X (fun B hb => by have := bad B hb;omega)
    omega

/-- The new carrier comes from a previously untouched row. -/
theorem chain
    (a : Live n c K k b A) (ok : ∀ B ∈ X, Fresh n c K k b B)
    (tot : A.sum + X.sum.sum = c*(X.card+1)) :
    ∃ G : Fin (X.card+1) → Bag, (∀ i, (G i).card=n ∧ (G i).sum=c) ∧
      ∑ i, G i=A+X.sum := by
  induction X using Multiset.strongInductionOn generalizing A with
  | _ X ih =>
    by_cases z : X=0
    · subst X
      simp only [Multiset.sum_zero,add_zero,Multiset.card_zero,zero_add,mul_one] at tot
      have one : ∃ G : Fin 1 → Bag, (∀ i, (G i).card=n ∧ (G i).sum=c) ∧ ∑ i, G i=A :=
        ⟨fun _ => A,fun _ => ⟨a.size,tot⟩,by simp only [sum_const,card_univ,Fintype.card_fin,one_nsmul]⟩
      rw [Multiset.sum_zero,add_zero]
      exact one
    have many : 1≤X.card := by
      by_contra! bad;exact z (Multiset.card_eq_zero.mp (by omega))
    obtain ⟨B,hb,cross⟩ := opposite many tot
    obtain ⟨R,eq⟩ := Multiset.exists_cons_of_mem hb
    obtain ⟨U,V,uv,cu,wu,cv⟩ := handoff a (ok B hb) cross
    have sub (Y) (hy : Y∈R) := ok Y (by rw [eq];simp [hy])
    have e := congrArg Multiset.sum uv
    rw [Multiset.sum_add,Multiset.sum_add] at e
    rw [eq,Multiset.sum_cons,Multiset.sum_add,Multiset.card_cons,Nat.mul_succ] at tot
    obtain ⟨F,g,f⟩ := ih R (by rw [eq]; exact Multiset.lt_cons_self _ _) cv sub (by omega)
    rw [eq,Multiset.card_cons,Multiset.sum_cons]
    refine ⟨Fin.cons U F,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro cu wu
      | succ j => simpa using g j
    · rw [Fin.sum_univ_succ];simp [f,← add_assoc,uv]

/-- A sufficient criterion for arbitrary inventories. It does not require
monotone multiplicities. Each row supplies two separate banks. -/
theorem equalize (hm : 1≤m)
    (F : Fin m → Bag) (ok : ∀ i, Fresh n c K k b (F i))
    (total : (∑ i, F i).sum=c*m) :
    ∃ G : Fin m → Bag, (∀ i, (G i).card=n ∧ (G i).sum=c) ∧
      ∑ i, G i=∑ i, F i := by
  let P := (univ : Finset (Fin m)).val.map F
  have card : P.card=m := by simp [P]
  have cover : P.sum=∑ i, F i := rfl
  obtain ⟨A,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<P.card by omega)
  obtain ⟨X,e⟩ := Multiset.exists_cons_of_mem ha
  have src (B) (hb : B∈P) : Fresh n c K k b B := by
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
    exact ok i
  have a := src A ha
  have p : Live n c K k b A := a.live
  rw [e,Multiset.card_cons] at card
  rw [e,Multiset.sum_cons] at cover
  have g := chain p (X:=X) (fun B hb => src B (by rw [e];simp [hb]))
    (by rw [← Multiset.sum_add,cover,card,total])
  rwa [card,cover] at g
end ExchangeBank
