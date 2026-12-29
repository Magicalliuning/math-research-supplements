import OddTrade
/-!
Eliminating a row with one unit and n twos by a second optimality test.
Liuning Peng with OpenAI Codex after @Alex-Bouchet #3264765.
-/
namespace Savings.Odd
open Finset
variable {P : Pool} {B D : Bag} {c s : ℕ}

def twos (k : ℕ) := Multiset.replicate k 1

lemma twos_weight (k : ℕ) : weight (twos k) = 2*k := by
  simp [weight,twos,Multiset.sum_replicate,smul_eq_mul];omega

lemma twos_sum (k : ℕ) : (twos k).sum = k := by
  simp [twos,Multiset.sum_replicate,smul_eq_mul]

lemma twos_pos (k : ℕ) : Pos (twos k) := by
  intro v hv
  have := (Multiset.mem_replicate.mp hv).2
  omega

lemma all_twos (pos : Pos B) (eq : B.card=B.sum) : B = twos B.card := by
  induction B using Multiset.induction_on with
  | empty => simp [twos]
  | cons v B ih =>
    obtain ⟨pv,pb⟩ := pos_cons.mp pos
    rw [Multiset.card_cons,Multiset.sum_cons] at eq
    have := pb.le
    have same := ih pb (by omega)
    rw [Multiset.card_cons,show v=1 by omega]
    unfold twos at *
    rw [Multiset.replicate_succ]
    exact congrArg (fun L : Bag => 1 ::ₘ L) same

lemma exceptional (cs : c+1=2*s) (pos : Pos B) (bad : B.sum < s)
    (few : c-weight B < 2) : B = twos (s-1) := by
  unfold weight at few
  have := pos.le
  exact (all_twos pos (by omega)).trans (congrArg twos (by omega))

lemma substitute {B' D' : Bag} (h : Best c s P) (hb : B ∈ P) (hd : D ∈ P) (ne : B ≠ D)
    (lb : Legal c B') (ld : Legal c D') (same : B'+D' = B+D)
    (le : loss s B'+loss s D' ≤ loss s B+loss s D) :
    ∃ Q, Best c s Q ∧ B' ∈ Q ∧ Q.card=P.card ∧ Q.sum=P.sum ∧
      loss s B'+loss s D' = loss s B+loss s D := by
  obtain ⟨F,e⟩ := Multiset.exists_cons_of_mem hb
  rw [e,Multiset.mem_cons] at hd
  obtain ⟨G,f⟩ := Multiset.exists_cons_of_mem (hd.resolve_left ne.symm)
  have pool : P=B ::ₘ D ::ₘ G := by rw [e,f]
  let Q := B' ::ₘ D' ::ₘ G
  have card : Q.card=P.card := by simp [Q,pool]
  have cover : Q.sum=P.sum := by
    simp only [Q,pool,Multiset.sum_cons,← add_assoc,same]
  have legal (A) (ha : A ∈ Q) : Legal c A := by
    simp only [Q,Multiset.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · exact lb
    · exact ld
    · exact h.ok A (by rw [pool];simp [ha])
  have best := h.best Q card cover legal
  have cp : cost s P = loss s B+loss s D+cost s G := by simp [cost,pool,add_assoc]
  have cq : cost s Q = loss s B'+loss s D'+cost s G := by simp [cost,Q,add_assoc]
  refine ⟨Q,⟨legal,?_⟩,by simp [Q],card,cover,by omega⟩
  intro A hA eA la
  have := h.best A (hA.trans card) (eA.trans cover) la
  omega

lemma escape {p q : ℕ} {R : Bag}
    (cs : c+1=2*s) (h : Best c s P) (hb : twos (s-1) ∈ P)
    (hd : p ::ₘ q ::ₘ R ∈ P) (pp : 2 ≤ p) (pq : p ≤ q) :
    ∃ Q : Pool, Best c s Q ∧ Q.card = P.card ∧ Q.sum = P.sum ∧
      ∃ B ∈ Q, B.sum < s ∧ 2 ≤ c-weight B := by
  have leg := h.ok _ hd
  have po := leg.pos
  have cap := leg.cap
  rw [pos_cons,pos_cons] at po
  rw [weight_cons,weight_cons] at cap
  have ne : twos (s-1) ≠ p ::ₘ q ::ₘ R := by
    intro e
    have mem : p ∈ twos (s-1) := by rw [e];simp
    have := (Multiset.mem_replicate.mp mem).2
    omega
  have slack := po.2.2.le
  let k := if weight R+q+1+2*p ≤ c then p else (p+1)/2
  let d := s-1-k
  have ds : d+k = s-1 := by dsimp [d,k];split <;> omega
  let B := p ::ₘ twos d
  let D := twos k + (q ::ₘ R)
  have same : B+D = twos (s-1)+(p ::ₘ q ::ₘ R) := by
    have e : twos (s-1) = twos d + twos k := by rw [← ds,twos,twos,twos,Multiset.replicate_add]
    unfold B D
    simp only [e,Multiset.cons_add,Multiset.add_cons,add_assoc]
    rw [Multiset.cons_swap]
  have wb : weight B = 2*d+p+1 := by rw [show B=p ::ₘ twos d from rfl,weight_cons,twos_weight]
  have wd : weight D = 2*k+(weight R+q+1) := by unfold D;rw [weight_add,twos_weight,weight_cons]
  have sb : B.sum = p+d := by unfold B;rw [Multiset.sum_cons,twos_sum]
  have sd : D.sum = k+(q+R.sum) := by unfold D;rw [Multiset.sum_add,twos_sum,Multiset.sum_cons]
  have kt : (k = p ∧ weight R+q+1+2*p ≤ c) ∨ (k=(p+1)/2 ∧ c < weight R+q+1+2*p) := by dsimp [k];split <;> omega
  have lb : Legal c B := ⟨pos_cons.mpr ⟨by omega,twos_pos _⟩,by omega⟩
  have ld : Legal c D := ⟨pos_add.mpr ⟨twos_pos _,pos_cons.mpr po.2⟩,by omega⟩
  have bound : (k=p ∧ B.sum=s-1 ∧ D.sum=(p ::ₘ q ::ₘ R).sum) ∨
      (s ≤ B.sum ∧ s ≤ D.sum) := by
    unfold weight at kt cap
    have orig : (p ::ₘ q ::ₘ R).sum = p+(q+R.sum) := by simp
    rw [orig]
    omega
  obtain ⟨Q,bq,mem,card,tot,eq⟩ := substitute h hb hd ne lb ld same (by
    unfold loss;rw [twos_sum];omega)
  unfold loss at eq
  rw [twos_sum] at eq
  exact ⟨Q,bq,card,tot,B,mem,by omega,by omega⟩

end Savings.Odd
