import InnerSplit

/-!
A pair of copies of the interval r through c−r repairs any positive
group of weight c, for 1≤r<n and 2r≤c.
Liuning Peng with OpenAI Codex. The complete-layer cut is credited
in RunCuts. The initial and final guards permit a shorter interval.
-/
namespace RunCuts
open PositiveBlocks Finset
variable {n c r q p : ℕ} {A U W : Bag}

def middle (c r : ℕ) := Ico (r-1) (c-r)
def inward (c r : ℕ) := supply c (middle c r)

lemma range_mid (pr : 1≤r) : middle c r ⊆ range (c-1) := by
  intro i hi
  have := mem_Ico.mp hi
  rw [mem_range];omega

lemma middle_card (c r : ℕ) : (inward c r).card = 2*(middle c r).card := by
  simp only [inward,supply,pair,Multiset.card_sum,Multiset.card_add,Multiset.card_singleton,
    sum_const,smul_eq_mul]
  ring

lemma middle_weight (c : ℕ) (pr : 1≤r) :
    (inward c r).sum = c*(middle c r).card := by
  rw [inward,supply,Multiset.sum_sum]
  calc
    _ = ∑ _i ∈ middle c r, c := by
      apply sum_congr rfl;intro i hi
      have := mem_range.mp (range_mid pr hi)
      simp only [pair,Multiset.sum_add,Multiset.sum_singleton]
      omega
    _ = _ := by simp [mul_comm]

private lemma continue_run (pr : 1≤r) (hn : 3≤n)
    (M : Bag) (pos : ∀ v ∈ M, 1≤v) (lu : U.card<n) (lw : W.card<n)
    (su : r≤U.sum) (sw : r≤W.sum) (eq : U.sum + M.sum + W.sum=c)
    (S : Finset ℕ) (sub : S ⊆ range (c-1))
    (free : ∀ i, U.sum ≤ i+1 → i+1+r≤c → i ∈ S) :
    Short n c (U+M+W+supply c S) := by
  induction M using Multiset.induction_on generalizing U S with
  | empty =>
    rw [Multiset.sum_zero] at eq
    let i := U.sum-1
    have e : i+1=U.sum := by unfold i;omega
    have mem := free i (by omega) (by omega)
    have left : Short n c (U+{c-U.sum}) := Short.one
      (by rw [Multiset.sum_add,Multiset.sum_singleton];omega)
      (by rw [Multiset.card_add,Multiset.card_singleton];omega)
    have right : Short n c (W+{U.sum}) := Short.one
      (by rw [Multiset.sum_add,Multiset.sum_singleton];omega)
      (by rw [Multiset.card_add,Multiset.card_singleton];omega)
    have rest : Short n c (supply c (S.erase i)) :=
      unused (by omega) (fun _ h => sub (mem_erase.mp h).2)
    have cut : supply c S = pair c i+supply c (S.erase i) := (add_sum_erase _ _ mem).symm
    rw [add_zero,cut,pair,e]
    convert (left.add right).add rest using 1
    apply Multiset.ext.mpr; intro v; simp only [Multiset.count_add];omega
  | cons x M ih =>
    rw [Multiset.sum_cons] at eq
    have px := pos x (by simp)
    let i := U.sum-1
    have e : i+1=U.sum := by unfold i;omega
    have mem := free i (by omega) (by omega)
    have left : Short n c (U+{c-U.sum}) := Short.one
      (by rw [Multiset.sum_add,Multiset.sum_singleton];omega)
      (by rw [Multiset.card_add,Multiset.card_singleton];omega)
    let V : Bag := {U.sum}+{x}
    have val : V.sum=U.sum+x := by simp [V]
    have len : V.card=2 := by simp [V]
    have tail := ih (U:=V) (fun v hv => pos v (by simp [hv])) (by omega) (by omega) (by omega)
      (S.erase i) (fun _ h => sub (mem_erase.mp h).2)
      (fun j a b => mem_erase.mpr ⟨by omega,free j (by omega) b⟩)
    have cut : supply c S = pair c i+supply c (S.erase i) := (add_sum_erase _ _ mem).symm
    rw [cut,pair,e,← Multiset.singleton_add]
    unfold V at tail
    convert left.add tail using 1
    apply Multiset.ext.mpr; intro v; simp only [Multiset.count_add];omega

theorem repair_middle (pr : 1≤r) (rn : r<n) (mid : 2*r≤c) (hn : 3≤n)
    (pos : ∀ v ∈ A, 1≤v) (wt : A.sum=c) :
    Short n c (A+inward c r) := by
  by_cases short : A.card≤n
  · exact (Short.one wt short).add (unused (by omega) (range_mid pr))
  obtain ⟨U,W,M,e,su,lu,sw,lw,pm⟩ := guards (r:=r) pos (by omega) (by omega)
  rw [e,Multiset.sum_add,Multiset.sum_add] at wt
  rw [e]
  exact continue_run pr hn M pm (by omega) (by omega) su sw wt _ (range_mid pr)
    (fun i a b => mem_Ico.mpr (by omega))
end RunCuts
