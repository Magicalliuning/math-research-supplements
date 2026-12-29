import LinearMaxBad

/-!
A count of the labels 2, c−2 and c−1 forces a row with two units,
unless one of the other trades already works.
Liuning Peng with OpenAI Codex, after @Alex-Bouchet #3265117.
-/
namespace Savings.Linear
variable {s c b : ℕ} {A B : Bag} {P : Pool}

lemma at_end (pb : 1 ≤ b) (hs : 64*b ≤ s) (cs : c+b=2*s)
    (leg : Legal c A) (one : units c A=1) (poor : ¬ Rich b A)
    (no : A.count 1=0) : A.count (c-2) = 1 := by
  have po := leg.pos
  have all (i) (hi : i ∈ A) : 2 ≤ i := by
    have := po i hi
    have bad : i ≠ 1 := by
      intro e
      subst i
      have := Multiset.count_pos.mpr hi
      omega
    omega
  unfold units at one
  have nz : 1 ≤ A.card := by
    by_contra! bad
    rw [Multiset.card_eq_zero.mp (show A.card=0 by omega)] at one
    simp [weight] at one; omega
  obtain ⟨p,R,e,lo⟩ := min_item nz
  have pp := all p (by rw [e];simp)
  have r (i) (hi : i ∈ R) : 2 ≤ i := all i (by rw [e];simp [hi])
  rw [e,weight_cons] at one
  by_cases er : R = 0
  · rw [er] at one
    simp only [weight,Multiset.sum_zero,Multiset.card_zero] at one
    rw [e,er,show p=c-2 by omega,Multiset.count_cons]
    simp
  · have enough : 1 ≤ R.card := by
      by_contra! bad; exact er (Multiset.card_eq_zero.mp (by omega))
    obtain ⟨q,T,u,_⟩ := min_item enough
    have qm : q ∈ R := by rw [u];simp
    have pq := lo q (by rw [e];simp [qm])
    have le := card_cost r
    have ql : q ≤ R.sum := by rw [u,Multiset.sum_cons]; omega
    apply (poor ⟨p,R,e,pp,?_,q,qm,pq⟩).elim
    unfold surplus
    unfold weight at one
    omega

lemma low_end (pb : 1 ≤ b) (hs : 64*b ≤ s) (cs : c+b=2*s)
    (leg : Legal c A) (few : units c A ≤ 1) (mem : c-3 ∈ A) :
    units c A = 0 ∧ A.count (c-3) = 1 ∧ A.count 1 = 1 := by
  obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem mem
  have cap := leg.cap
  have pos := leg.pos
  unfold units at *
  rw [e,weight_cons] at cap few
  rw [e,pos_cons] at pos
  have le := pos.2.le
  unfold weight at cap few
  have nt : 1 ≤ T.card := by
    by_contra! bad
    rw [Multiset.card_eq_zero.mp (show T.card=0 by omega)] at few
    simp at few; omega
  obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
  rw [Multiset.card_singleton,Multiset.sum_singleton] at le cap
  rw [e,show j=1 by omega,weight_cons]
  have neq : c-3 ≠ 1 := by omega
  simp [weight,neq,Ne.symm neq]
  omega

lemma count_cost (pb : 1 ≤ b) (hs : 64*b ≤ s) (cs : c+b=2*s)
    (leg : Legal c A) (few : units c A ≤ 1)
    (empty : Rich b A → units c A = 0) :
    units c A + A.count (c-3) ≤ A.count 1 + A.count (c-2) := by
  by_cases m : c-3 ∈ A
  · have := low_end pb hs cs leg few m;omega
  · have z := Multiset.count_eq_zero.mpr m
    by_cases f : units c A=1
    · by_cases no : A.count 1=0
      · have := at_end pb hs cs leg f (fun h => by have := empty h;omega) no
        omega
      · omega
    · omega

lemma strict_count (h : Worst c s P B) (pb : 1 ≤ b) (hs : 64*b ≤ s)
    (cs : c+b=2*s) (z : units c B=0) :
    units c B + B.count (c-3) < B.count 1 + B.count (c-2) := by
  have no : c-3 ∉ B := by
    intro mem
    obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem mem
    have := h.bad
    rw [e,Multiset.sum_cons] at this
    omega
  have ze := Multiset.count_eq_zero.mpr no
  have fewtw := spare_twos (j:=1) h cs (by omega) (by omega)
  obtain ⟨T,e⟩ := fewtw
  have one : 1 ∈ B := by rw [e]; simp [Odd.twos]
  have := Multiset.count_pos.mpr one
  omega

def amount (c : ℕ) (P : Pool) := (P.map (units c)).sum

lemma source (h : Worst c s P B) (pb : 1 ≤ b) (hs : 64*b ≤ s)
    (cs : c+b=2*s) (z : units c B=0)
    (empty : ∀ A ∈ P, Rich b A → units c A=0)
    (tw : P.sum.count 1 ≤ amount c P)
    (high : P.sum.count (c-2) ≤ P.sum.count (c-3)) :
    ∃ A ∈ P, 2 ≤ units c A := by
  by_contra! small
  have all (R : Pool) (sub : ∀ A ∈ R, A ∈ P) :
      amount c R + R.sum.count (c-3) ≤ R.sum.count 1 + R.sum.count (c-2) := by
    induction R using Multiset.induction_on with
    | empty => simp [amount]
    | cons A R ih =>
      have a := sub A (by simp)
      have le := count_cost pb hs cs (h.best.ok A a) (by have := small A a;omega) (empty A a)
      have lt := ih (fun X hx => sub X (by simp [hx]))
      have e : amount c (A ::ₘ R) = units c A + amount c R := by simp [amount]
      simp only [e,Multiset.sum_cons,Multiset.count_add]
      omega
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem h.mem
  have le := all R (fun X hx => by rw [e];simp [hx])
  have lt := strict_count h pb hs cs z
  have ex : amount c P = units c B + amount c R := by simp [amount,e]
  rw [ex,e, Multiset.sum_cons,Multiset.count_add] at tw
  rw [e, Multiset.sum_cons,Multiset.count_add,Multiset.count_add] at high
  omega
end Savings.Linear
