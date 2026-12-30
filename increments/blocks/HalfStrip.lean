import PlateauMoments
/-!
For triples, an odd low endpoint permits a batch half as large. Together
with the moment identities this handles all multiplicities at the
boundary c=3j+1 with constant counts on 0..j and j+1..c.
Liuning Peng with OpenAI Codex.
-/
namespace UniformStrip
open Finset OMA.S_finance_monotone_count_vector_blocks

def evenS (q : ℕ) : Bag := ∑ i ∈ range q, ({2*i} : Bag)
def oddS (q : ℕ) : Bag := ∑ i ∈ range q, ({2*i+1} : Bag)
def plusOne (j : ℕ) : Bag := ∑ i ∈ range j, ({i+1} : Bag)
def tips (j : ℕ) : Bag := {0}+{j}

lemma alternate (q : ℕ) : line (2*q)=evenS q+oddS q := by
  induction q with
  | zero => simp [line,evenS,oddS]
  | succ q ih =>
    have e : line (2*(q+1))=line (2*q)+{2*q}+{2*q+1} := by
      rw [show 2*(q+1)=2*q+1+1 by omega,line,line,sum_range_succ,sum_range_succ]
    have a : evenS (q+1)=evenS q+{2*q} := sum_range_succ _ _
    have b : oddS (q+1)=oddS q+{2*q+1} := sum_range_succ _ _
    rw [e,a,b,ih];ac_rfl

lemma alternate_last (q : ℕ) : line (2*q+1)=evenS (q+1)+oddS q := by
  have e : line (2*q+1) = line (2*q)+{2*q} := sum_range_succ _ _
  have a : evenS (q+1)=evenS q+{2*q} := sum_range_succ _ _
  rw [e,a,alternate];ac_rfl

lemma diagonal (j : ℕ) : Bundle 2 (2 • line (j+1)) (evenS (j+1)) := by
  rw [line,dist,evenS]
  apply Bundle.batch
  intro i _
  apply Bundle.one
  · rw [Multiset.nsmul_singleton,Multiset.card_replicate]
  · simp only [Multiset.nsmul_singleton,Multiset.sum_replicate,smul_eq_mul]

lemma consecutive (j : ℕ) : Bundle 2 (line j+plusOne j) (oddS j) := by
  rw [line,plusOne,← sum_add_distrib,oddS]
  apply Bundle.batch;intro i _
  apply Bundle.one
  · simp
  · rw [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton];omega

lemma edges (j : ℕ) : tips j+(line j+plusOne j)=2 • line (j+1) := by
  have e : line j+({j} : Bag)=line (j+1) := (sum_range_succ _ _).symm
  have d : plusOne j+({0} : Bag)=line (j+1) := (sum_range_succ' _ _).symm
  rw [tips,two_nsmul]
  conv_rhs => lhs;rw [← e]
  conv_rhs => rhs;rw [← d]
  ac_rfl

lemma boundary (u : ℕ) :
    Bundle 2 (line (2*u+1+1)+(u+1) • tips (2*u+1)) (evenS (2*u+1+1)) := by
  let k := u+1
  let j := 2*u+1
  have q : j+1=2*k := by unfold j k;omega
  have left : Bundle 2 (k • ({0} : Bag)+evenS k) (evenS k) := by
    have e : k • ({0} : Bag)=∑ _i ∈ range k, ({0} : Bag) := by rw [sum_const,card_range]
    rw [e,evenS,← sum_add_distrib]
    apply Bundle.batch;intro i _
    apply Bundle.one <;> simp
  have right : Bundle 2 (oddS k+k • ({j} : Bag))
      (∑ i ∈ range k, ({2*(k+i)} : Bag)) := by
    have e : k • ({j} : Bag)=∑ _i ∈ range k, ({j} : Bag) := by rw [sum_const,card_range]
    rw [e,oddS,← sum_add_distrib]
    apply Bundle.batch;intro i _
    apply Bundle.one
    · simp
    · rw [Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton];omega
  have total : evenS (j+1)=evenS k+(∑ i ∈ range k, ({2*(k+i)} : Bag)) := by
    rw [show j+1=k+k by omega,evenS,evenS,sum_range_add]
  change Bundle 2 (line (j+1)+k • tips j) (evenS (j+1))
  rw [total,q,alternate,tips,nsmul_add]
  convert left.join right using 1;ac_rfl

theorem half (u : ℕ) :
    let j := 2*u+1
    Bundle 2 ((2*j+1) • line (j+1)) ((u+1) • line (2*j+1)) := by
  intro j
  have layer : Bundle 2 (line (j+1)+(u+1) • tips j) (evenS (j+1)) := boundary u
  have law := (layer.join ((diagonal j).copies u)).join ((consecutive j).copies (u+1))
  have even : evenS (j+1)+u • evenS (j+1)=(u+1) • evenS (j+1) := by
    rw [succ_nsmul,add_comm]
  rw [even,← nsmul_add,← alternate_last] at law
  have eq : line (j+1)+(u+1) • tips j + u • 2 • line (j+1) +
      (u+1) • (line j+plusOne j) = (2*j+1) • line (j+1) := by
    calc
      _ = (line (j+1)+u • 2 • line (j+1)) +
          ((u+1) • tips j + (u+1) • (line j+plusOne j)) := by ac_rfl
      _ = _ := by
        rw [← nsmul_add,edges,times,times,add_comm (line (j+1)),← succ_nsmul,
          ← add_nsmul,show u*2+1+(u+1)*2=2*j+1 by unfold j;omega]
  rwa [eq] at law
end UniformStrip
