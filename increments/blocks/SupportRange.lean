import SupportRepair
/-!
A bounded-support range of the original integer problem.
Liuning Peng with OpenAI Codex.
-/
namespace Savings.Support
open Savings.Shift
open Finset OMA.S_finance_monotone_count_vector_blocks
lemma above_twice {k m n c b : ℕ} (hk : k+1 ≤ c) (pb : 1 ≤ b)
    (cs : c=2*n+b) (ks : 2*(k+1) ≤ n) (kb : k+b ≤ n) (mg : 5+b ≤ n)
    (y : ℕ → ℕ) (hy : ∀ i, i < k+1 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+1+1), y i = n*m)
    (wt : ∑ i ∈ range (k+1+1), i*y i = c*m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n (k+1) c (B i)) ∧
      ∑ i, B i = countMultiset (k+1) y := by
  let s := c-n
  have rel : c+b=2*s := by dsimp [s];omega
  obtain ⟨R,hR,r,ok⟩ := initial y hk (fun i _ hi => hy i hi) wt
  obtain ⟨P,hp,e,best⟩ := minimize s R ok
  have card := hp.trans hR
  have cover := e.trans r
  have H := moments y mass wt
  rw [← cover] at H
  have width : Fits k P := by
    intro i hi
    by_cases pi : 1 ≤ i
    · have := Multiset.count_pos.mpr hi
      rw [cover,count_index i k pi] at this
      split at this <;> omega
    · omega
  have h1 : y 1 ≤ y 0 := hy 0 (by omega)
  have tw : P.sum.count 1 ≤ y 1 := by
    rw [cover,count_index _ _ le_rfl]
    split
    · next hk => exact hy 1 (by omega)
    · omega
  have w : s*m+n*m = c*m := by unfold s;rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have m1 := H.1
  have m2 := H.2
  unfold weight at m2
  have avg : (6*s-2*b)*P.card ≤ charge raw P.sum := by
    rw [raw_total,card,show 6*s-2*b = 2*(c+s) by omega]
    nlinarith only [h1,m1,m2,w]
  have big : s*P.card ≤ charge index P.sum := by
    have eq := idx P.sum
    rw [card];omega
  have units := total_units best
  rw [card] at units
  refine reassemble y P card cover best.ok
    (repair pb (by omega) (by omega) (by omega) rel width best avg big ?_) H.1 H.2
  have : y 1=amount c P := by have := H.2;omega
  exact tw.trans_eq this

lemma reflect {K n m c : ℕ} (hm : 1 ≤ m) (y : ℕ → ℕ)
    (hy : ∀ v, v<K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m) : 2*c ≤ K*n := by
  have down (i j : ℕ) (ij : i≤j) (jk : j≤K) : y j ≤ y i := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hy j (by omega)).trans (ih (by omega))
  have flip (i j : ℕ) (ij : i≤j) (eq : i+j=K) : 2*(j*y j+i*y i) ≤ K*(y j+y i) := by
    nlinarith only [Nat.mul_le_mul ij (down i j ij (by omega)),
      Nat.mul_le_mul_left (j-i) (down i j ij (by omega)),
      Nat.mul_le_mul_right (y i) ij,Nat.mul_le_mul_right (y j) ij,
      congrArg (fun t => t*(y j+y i)) eq,congrArg (fun t => t*y i) (show j-i+i=j by omega),
      congrArg (fun t => t*y j) (show j-i+i=j by omega)]
  have u : 2*((∑ i ∈ range (K+1), i*y i)+(∑ i ∈ range (K+1), i*y i)) ≤
      K*((∑ i ∈ range (K+1), y i)+(∑ i ∈ range (K+1), y i)) := by
    conv_lhs => rhs; lhs; rw [← sum_range_reflect (fun i => i*y i) (K+1)]
    conv_rhs => rhs; lhs; rw [← sum_range_reflect y (K+1)]
    rw [← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rcases le_total i (K+1-1-i) with h|h
    · exact flip _ _ h (by omega)
    · rw [add_comm (_ * _) (_ * _),add_comm (y _) (y _)]
      exact flip _ _ h (by omega)
  rw [mass,wt] at u
  apply Nat.le_of_mul_le_mul_right _ hm
  nlinarith only [u]

theorem bounded :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → 2*K ≤ n → c + K ≤ 3*n+1 →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hk kn cn y hy mass wt
  rcases le_or_gt c (2*n) with h|h
  · exact twice n K m c hn hK hm hk h y hy mass wt
  have mg : c+5≤3*n := by
    have := reflect hm y hy mass wt
    by_cases sm : K≤4
    · have := Nat.mul_le_mul_right n sm;omega
    by_cases eq : K=5
    · subst K; omega
    omega
  cases K with
  | zero => omega
  | succ k => exact above_twice hk (b:=c-2*n) (by omega) (by omega) kn (by omega) (by omega) y hy mass wt
end Savings.Support
