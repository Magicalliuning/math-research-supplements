import IrreducibleTrade

/-!
For an arbitrary positive equal-sum partition on 1..K, all lengths can
simultaneously be brought within K−1 of each other. In particular a stock
of (K−2)(m−1) zeros suffices for padding when the total size is nm.
Liuning Peng with OpenAI Codex.
-/
namespace BlockTrade
open Finset
variable {m K c n z : ℕ} {stock : Bag}

private lemma change {M : Type} [AddCommMonoid M]
    (F G : Fin m → Bag) (φ : Bag → M) (i j : Fin m) (ne : i ≠ j)
    (same : ∀ k, k ≠ i → k ≠ j → G k=F k) :
    (∑ k, φ (G k)) + φ (F i) + φ (F j) = (∑ k, φ (F k)) + φ (G i) + φ (G j) := by
  have term (k : Fin m) :
      φ (G k) + (if k=i then φ (F i) else 0) + (if k=j then φ (F j) else 0) =
      φ (F k) + (if k=i then φ (G i) else 0) + (if k=j then φ (G j) else 0) := by
    by_cases ki : k=i
    · subst k;simp [ne, add_comm]
    by_cases kj : k=j
    · subst k;simp [ne.symm, add_comm]
    simp [ki,kj,same k ki kj]
  simpa [sum_add_distrib] using
    sum_congr (s₁:=univ) rfl fun k _ => term k

/-- This uses no monotonicity assumption. -/
theorem balance (pk : 0 < K) (range : ∀ x ∈ stock, 1 ≤ x ∧ x ≤ K)
    (F : Fin m → Bag) (wt : ∀ i, (F i).sum=c) (tot : ∑ i, F i=stock) :
    ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧ ∑ i, G i=stock ∧
      ∀ i j, (G i).card < (G j).card+K := by
  classical
  let energy (G : Fin m → Bag) := ∑ i, (G i).card^2
  let h := fun t => ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧
    ∑ i, G i=stock ∧ energy G=t
  have ex : ∃ t, h t := ⟨_,F,wt,tot,rfl⟩
  obtain ⟨G,vals,all,mg⟩ := Nat.find_spec ex
  refine ⟨G,vals,all,?_⟩
  intro i j
  by_contra! bad
  have ne : i ≠ j := by intro e;subst i;omega
  have inside (l) (v) (hv : v ∈ G l) : 1 ≤ v ∧ v ≤ K := by
    apply range
    rw [← all];exact Multiset.mem_sum.mpr ⟨l,mem_univ _,hv⟩
  obtain ⟨X,U,Y,V,gi,gj,eq,gain,lim,nz⟩ :=
    trade pk ((vals i).trans (vals j).symm) (by omega)
      (fun v hv => (inside i v hv).1) (fun v hv => (inside j v hv).2)
  let A := Y+U
  let B := X+V
  let H := fun k => if k=i then A else if k=j then B else G k
  have hi : H i=A := by simp [H]
  have hj : H j=B := by simp [H,ne.symm]
  have same (k) (ki : k ≠ i) (kj : k ≠ j) : H k=G k := by simp [H,ki,kj]
  have conserve : G i + G j = A+B := by unfold A B;rw [gi,gj];ac_rfl
  have hsum : ∑ k, H k=stock := by
    have t := change G H id i j ne same
    simp only [id_eq,hi,hj,all,add_assoc,conserve] at t
    exact add_right_cancel t
  have hwt (k) : (H k).sum=c := by
    by_cases ki : k=i
    · subst k;rw [hi,← vals i,gi,Multiset.sum_add,Multiset.sum_add,eq]
    by_cases kj : k=j
    · subst k;rw [hj,← vals j,gj,Multiset.sum_add,Multiset.sum_add,← eq]
    rw [same _ ki kj,vals]
  have low := Nat.find_min' ex (m:=energy H) ⟨H,hwt,hsum,rfl⟩
  rw [← mg] at low
  have t := change G H (fun R => R.card ^ 2) i j ne same
  rw [hi,hj] at t
  unfold energy at low
  have best : (G i).card^2+(G j).card^2 ≤ A.card^2+B.card^2 := by omega
  have gap : U.card > V.card := by
    rw [gi,gj,Multiset.card_add,Multiset.card_add] at bad;omega
  unfold A B at best
  rw [gi,gj,Multiset.card_add,Multiset.card_add,Multiset.card_add,Multiset.card_add] at best
  have p := Nat.mul_pos (show 0<X.card-Y.card by omega) (show 0<U.card-V.card by omega)
  have e1 : X.card-Y.card+Y.card=X.card := by omega
  have e2 : U.card-V.card+V.card=U.card := by omega
  nlinarith only [best,p,congrArg (fun d => d*(U.card-V.card)) e1,
    congrArg (fun d => X.card*d) e2,congrArg (fun d => Y.card*d) e2]

theorem lengths (pk : 0 < K) (range : ∀ x ∈ stock, 1 ≤ x ∧ x ≤ K)
    (F : Fin m → Bag) (wt : ∀ i, (F i).sum=c) (tot : ∑ i, F i=stock)
    (mass : stock.card+z=n*m) (room : (K-2)*(m-1) ≤ z) :
    ∃ G : Fin m → Bag, (∀ i, (G i).sum=c) ∧ ∑ i, G i=stock ∧ ∀ i, (G i).card≤n := by
  obtain ⟨G,wg,eg,d⟩ := balance pk range F wt tot
  refine ⟨G,wg,eg,?_⟩
  intro i
  by_contra! long
  have le (j : Fin m) : n ≤ (G j).card + (K-2) := by have := d i j;omega
  have h := sum_le_sum (s:=univ.erase i) (fun j _ => le j)
  rw [sum_add_distrib,sum_const,sum_const,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,mul_comm (m-1) (K-2)] at h
  have total : (∑ j ∈ univ.erase i, (G j).card) + (G i).card = stock.card := by
    rw [sum_erase_add _ _ (mem_univ i),← Multiset.card_sum,eg]
  have mn : (m-1)*n + n = n*m := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ m by have := i.isLt;omega),mul_comm]
  omega
end BlockTrade
