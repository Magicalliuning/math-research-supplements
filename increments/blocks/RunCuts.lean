import Layers
import Padding

/-!
Repair one positive run with two complete layers. The cuts at partial
sums are the construction discussed by @Alex-Bouchet on the R2.H1 board
(notes 3265053 and 3267020). We assign a separate stock to each long run
and prove the exact inventory identity. Liuning Peng with OpenAI Codex.
-/
namespace RunCuts
open PositiveBlocks Finset
variable {n c m : ℕ} {A B : Bag}

inductive Short (n c : ℕ) : Bag → Prop
  | empty : Short n c 0
  | cons {X Y : Bag} : X.sum=c → X.card≤n → Short n c Y → Short n c (X+Y)

lemma Short.one (e : A.sum=c) (k : A.card≤n) : Short n c A := by
  simpa using Short.cons e k Short.empty

lemma Short.add (a : Short n c A) (b : Short n c B) : Short n c (A+B) := by
  induction a with
  | empty => simpa using b
  | cons e k _ ih => rw [add_assoc];exact .cons e k ih

lemma Short.copies (a : Short n c A) (r : ℕ) : Short n c (r • A) := by
  induction r with
  | zero => simpa using (Short.empty (c:=c) (n:=n))
  | succ r ih => rw [succ_nsmul];exact ih.add a

theorem Short.index (a : Short n c A) (pc : 0<c) (weight : A.sum=c*m) :
    ∃ F : Fin m → Bag, (∀ i, (F i).sum=c ∧ (F i).card≤n) ∧ ∑ i, F i=A := by
  induction a generalizing m with
  | empty =>
    have : m=0 := by simp [pc.ne'] at weight;exact weight
    subst m; exact ⟨fun _ => 0, fun i => Fin.elim0 i, by simp⟩
  | @cons X Y wx cx _ ih =>
    rw [Multiset.sum_add,wx] at weight
    cases m with
    | zero => simp at weight;omega
    | succ m =>
      rw [Nat.mul_succ] at weight
      obtain ⟨F,g,e⟩ := ih (m:=m) (by omega)
      refine ⟨Fin.cons X F,?_,?_⟩
      · intro i;cases i using Fin.cases with
        | zero => simpa using And.intro wx cx
        | succ j => simpa using g j
      · rw [Fin.sum_univ_succ];simp [e]

def pair (c i : ℕ) : Bag := {i+1}+{c-(i+1)}
def supply (c : ℕ) (S : Finset ℕ) : Bag := ∑ i ∈ S, pair c i
def double (c : ℕ) := supply c (range (c-1))

lemma double_formula (pc : 1≤c) : double c=row (c-1)+row (c-1) := by
  unfold double supply pair row
  rw [sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => ({i+1} : Bag)) (c-1)]
  apply sum_congr rfl; intro i hi
  have := mem_range.mp hi
  rw [show c-(i+1) = c-1-1-i+1 by omega]

lemma double_card (c) : (double c).card = 2*(c-1) := by
  simp only [double,supply,pair,Multiset.card_sum,Multiset.card_add,Multiset.card_singleton,
    sum_const,card_range,smul_eq_mul]
  ring

lemma double_sum (c) : (double c).sum = c*(c-1) := by
  unfold double supply
  rw [Multiset.sum_sum]
  calc
    _ = ∑ _i ∈ range (c-1), c := by
      apply sum_congr rfl;intro i hi
      have := mem_range.mp hi
      rw [pair,Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_singleton]
      omega
    _ = _ := by simp [mul_comm]

lemma unused (hn : 2 ≤ n) {S : Finset ℕ} (sub : S ⊆ range (c-1)) :
    Short n c (supply c S) := by
  induction S using Finset.induction_on with
  | empty => simp [supply,Short.empty]
  | @insert i S hi ih =>
    have a := mem_range.mp (sub (mem_insert_self i S))
    rw [supply,sum_insert hi]
    apply Short.add _ (ih (fun j hj => sub (mem_insert_of_mem hj)))
    apply Short.one
    · simp only [pair,Multiset.sum_add,Multiset.sum_singleton];omega
    · simpa [pair] using hn

/-- The first item is the running prefix. Its successive values strictly
increase, so removing a cut token never obstructs a later cut. -/
lemma stitch (hn : 3 ≤ n) (A : Bag) (a : ℕ) (pa : 0<a) (pos : ∀ v ∈ A, 0<v)
    (target : a + A.sum=c) (S : Finset ℕ) (sub : S ⊆ range (c-1))
    (free : ∀ i, a≤i → i<c-1 → i ∈ S) :
    Short n c ((a ::ₘ A)+supply c S) := by
  induction A using Multiset.induction_on generalizing a S with
  | empty =>
    exact (Short.one (by simpa using target) (by simp;omega)).add (unused (by omega) sub)
  | cons x A ih =>
    have px := pos x (by simp)
    have p (v) (hv : v ∈ A) := pos v (by simp [hv])
    rw [Multiset.sum_cons] at target
    by_cases endpt : A=0
    · subst A
      apply Short.add _ (unused (by omega) sub)
      apply Short.one <;> simp at * <;> omega
    have rem : 0<A.sum := by
      have e : 0 < A.card := by
        by_contra! z;exact endpt (Multiset.card_eq_zero.mp (by omega))
      exact e.trans_le (PositiveBlocks.row_length A p).1
    let i := a+x-1
    have eq : i+1=a+x := by unfold i;omega
    have ci : i<c-1 := by omega
    have hi := free i (by omega) ci
    have tail := ih (a+x) (by omega) p (by omega) (S.erase i)
      (fun j hj => sub (mem_erase.mp hj).2) (fun j aj cj =>
        mem_erase.mpr ⟨by omega,free _ (by omega) cj⟩)
    have top : Short n c (({a} : Bag)+{x}+{c-(a+x)}) := by
      apply Short.one
      · simp only [Multiset.sum_add,Multiset.sum_singleton];omega
      · simp only [Multiset.card_add,Multiset.card_singleton];omega
    have split : supply c S = pair c i + supply c (S.erase i) := (add_sum_erase _ _ hi).symm
    rw [split,pair,eq]
    convert top.add tail using 1
    apply Multiset.ext.mpr
    intro v
    simp only [← Multiset.singleton_add,Multiset.count_add]
    omega

theorem cut_run (hn : 3 ≤ n) (pc : 0<c) (pos : ∀ v ∈ A, 0<v) (sum : A.sum=c) :
    Short n c (A+double c) := by
  induction A using Multiset.induction_on with
  | empty => simp at sum;omega
  | cons x A _ =>
    rw [Multiset.sum_cons] at sum
    exact stitch hn A x (pos x (by simp)) (fun v hv => pos v (by simp [hv])) sum _
      (fun _ h => h) (fun _ _ h => mem_range.mpr h)

end RunCuts
