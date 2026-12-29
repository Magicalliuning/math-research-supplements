import Positive
/-!
Repairing length by exchanging a positive entry for several smaller ones.
Liuning Peng with OpenAI Codex, after @Alex-Bouchet, parent board
notes 3261370 and 3262445. Each stored index p stands for p+1.
-/
namespace Savings
open Finset
abbrev Bag := Multiset ℕ
abbrev Pool := Multiset Bag
def weight (B : Bag) := B.sum+B.card
def loss (s : ℕ) (B : Bag) := s-B.sum
def cost (s : ℕ) (P : Pool) := (P.map (loss s)).sum
def Pos (B : Bag) := ∀ x ∈ B, 1 ≤ x

structure Legal (c : ℕ) (B : Bag) : Prop where
  pos : Pos B
  cap : weight B ≤ c

structure Best (c s : ℕ) (P : Pool) : Prop where
  ok : ∀ B ∈ P, Legal c B
  best : ∀ Q : Pool, Q.card = P.card → Q.sum = P.sum →
    (∀ B ∈ Q, Legal c B) → cost s P ≤ cost s Q

variable {c s : ℕ} {A B D E : Bag} {P : Pool}

lemma minimize (s : ℕ) (P : Pool) (ok : ∀ B ∈ P, Legal c B) :
    ∃ Q : Pool, Q.card = P.card ∧ Q.sum = P.sum ∧ Best c s Q := by
  classical
  let H (r : ℕ) := ∃ Q : Pool, Q.card = P.card ∧ Q.sum = P.sum ∧
    (∀ B ∈ Q, Legal c B) ∧ cost s Q = r
  have h : ∃ r, H r := ⟨_,P,rfl,rfl,ok,rfl⟩
  obtain ⟨Q,hq,eq,oq,cq⟩ := Nat.find_spec h
  refine ⟨Q,hq,eq,oq,?_⟩
  intro R cr er hr
  rw [cq]
  exact Nat.find_min' h ⟨R,cr.trans hq,er.trans eq,hr,rfl⟩

lemma pos_add : Pos (A+B) ↔ Pos A ∧ Pos B := by
  simp [Pos,Multiset.mem_add,or_imp,forall_and]
lemma pos_cons {p : ℕ} : Pos (p ::ₘ A) ↔ 1 ≤ p ∧ Pos A := by
  simp [Pos,Multiset.mem_cons,or_imp,forall_and]

lemma Pos.le (h : Pos B) : B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    obtain ⟨px,pb⟩ := pos_cons.mp h
    have := ih pb
    rw [Multiset.sum_cons,Multiset.card_cons]
    omega

lemma weight_add (B D : Bag) : weight (B+D) = weight B + weight D := by
  simp only [weight,Multiset.sum_add,Multiset.card_add]; omega
lemma weight_cons (x : ℕ) (B : Bag) : weight (x ::ₘ B) = weight B+x+1 := by
  simp only [weight,Multiset.sum_cons,Multiset.card_cons]; omega

lemma Pos.enough (h : Pos B) (sc : 2*s ≤ c) (short : B.sum < s) :
    ∀ v ∈ B, v+1 ≤ c-weight B := by
  intro v hv
  obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hv
  rw [e] at h short ⊢
  have := (pos_cons.mp h).2.le
  rw [Multiset.sum_cons] at short
  rw [weight_cons,weight]
  omega

lemma take {t u : ℕ} (B : Bag) (pos : 1 ≤ t) (fit : t ≤ weight B + u)
    (_free : 1 ≤ u) (h : ∀ v ∈ B, v+1 ≤ u) :
    ∃ Q R : Bag, B=Q+R ∧ weight Q < t ∧ t ≤ weight Q+u := by
  induction B using Multiset.induction_on generalizing t with
  | empty => exact ⟨0,0,by simp,by simp [weight]; omega,fit⟩
  | cons v B ih =>
    by_cases small : t ≤ u
    · exact ⟨0,v ::ₘ B,by simp,by simp [weight]; omega,by simpa [weight]⟩
    have := h v (by simp)
    rw [weight_cons] at fit
    obtain ⟨Q,R,eq,wq,qu⟩ := ih (t:=t-(v+1)) (by omega) (by omega)
      (fun x hx => h x (by simp [hx]))
    exact ⟨v ::ₘ Q,R,by rw [eq,Multiset.cons_add],by rw [weight_cons];omega,
      by rw [weight_cons];omega⟩

theorem shorten {p : ℕ} (hB : Legal c B) (bad : B.sum < s) (sc : 2*s ≤ c)
    (pp : 1 ≤ p) (pc : p+1 ≤ c) :
    ∃ Q R : Bag, B=Q+R ∧ weight Q ≤ p ∧ Legal c (p ::ₘ R) ∧
      loss s (p ::ₘ R) < loss s B := by
  have le := hB.pos.le
  have enough := hB.pos.enough sc bad
  have slack : 1 ≤ c-weight B := by unfold weight;omega
  obtain ⟨Q,R,e,wq,qu⟩ := take (t:=p+1) B (by omega) (by omega) slack enough
  have pos := hB.pos
  rw [e,pos_add] at pos
  rw [e,weight_add] at slack qu
  have gain : Q.sum < p := by
    by_cases z : Q.card = 0
    · rw [Multiset.card_eq_zero.mp z];simp;omega
    · unfold weight at wq;omega
  refine ⟨Q,R,e,by omega,⟨pos_cons.mpr ⟨pp,pos.2⟩,by rw [weight_cons];omega⟩,?_⟩
  rw [e,Multiset.sum_add] at bad
  simp only [loss,Multiset.sum_cons,e,Multiset.sum_add]
  omega

lemma no_single (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s) (sc : 2*s ≤ c)
    {p : ℕ} (hd : p ::ₘ D ∈ P) : D.sum < s := by
  by_contra! big
  have leg := h.ok _ hd
  have ⟨pp,pd⟩ := pos_cons.mp leg.pos
  have le := leg.cap
  rw [weight_cons] at le
  obtain ⟨Q,R,e,wq,lg,im⟩ := shorten (h.ok _ hb) bad sc pp (by omega : p+1 ≤ c)
  have pq : Pos Q := (pos_add.mp (e ▸ (h.ok _ hb).pos : Pos (Q+R))).1
  have neq : p ::ₘ D ≠ B := by
    intro he
    rw [← he,Multiset.sum_cons] at bad; omega
  obtain ⟨P',eP⟩ := Multiset.exists_cons_of_mem hb
  rw [eP,Multiset.mem_cons] at hd
  obtain ⟨P'',eP'⟩ := Multiset.exists_cons_of_mem (hd.resolve_left neq)
  have pool := eP.trans (congrArg (fun U => B ::ₘ U) eP')
  have replace := h.best ((p ::ₘ R) ::ₘ (Q+D) ::ₘ P'') (by simp [pool])
    (by simp only [pool,Multiset.sum_cons,e];simp only [← Multiset.singleton_add]; ac_rfl)
    (by
      intro X hx
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact lg
      rcases Multiset.mem_cons.mp hx with rfl|hx
      · exact ⟨pos_add.mpr ⟨pq,pd⟩,by rw [weight_add]; omega⟩
      · exact h.ok _ (by rw [pool];simp [hx]))
  have ez : loss s (Q+D) = 0 := by unfold loss; rw [Multiset.sum_add]; omega
  simp only [pool,cost,Multiset.map_cons,Multiset.sum_cons,ez] at replace
  change loss s B + (loss s (p ::ₘ D) + cost s P'') ≤ loss s (p ::ₘ R) + (0+cost s P'') at replace
  omega
end Savings
