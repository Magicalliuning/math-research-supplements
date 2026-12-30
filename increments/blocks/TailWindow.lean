import PairReserves
import TailStock

/-!
Keep one complete batch at the last level with at least m copies.
Any sorted m-element piece above that barrier is controlled by the
upper tail of the original decreasing profile.
Liuning Peng with OpenAI Codex.
-/
namespace Reserves
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {a b K m n t w c : ℕ} {y z : ℕ → ℕ}

lemma decline (hy : ∀ i, i<K → y (i+1)≤y i) (ab : a≤b) (bk : b≤K) : y b ≤ y a := by
  induction b,ab using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => exact (hy _ (by omega)).trans (ih (by omega))

private lemma interior_card (z : ℕ → ℕ) (bk : b≤K) :
    ((countMultiset K z).filter (fun i => a<i ∧ i<b)).card = ∑ i ∈ Ico (a+1) b, z i := by
  let p := fun i => a<i ∧ i<b
  let h : Bag →+ Bag := {
    toFun := Multiset.filter p
    map_zero' := by simp
    map_add' := fun _ _ => Multiset.filter_add _ _ _ }
  have e : (range (K+1)).filter p = Ico (a+1) b := by
    ext i;rw [mem_filter,mem_range,mem_Ico];unfold p;omega
  change (h (countMultiset K z)).card = _
  rw [← e,countMultiset,map_sum,Multiset.card_sum,sum_filter]
  apply sum_congr rfl;intro i _
  change ((Multiset.replicate (z i) i).filter p).card = _
  by_cases pi : p i
  · rw [Multiset.filter_eq_self.mpr (by
      intro x hx;rw [(Multiset.mem_replicate.mp hx).2];exact pi),if_pos pi,Multiset.card_replicate]
  · rw [if_neg pi]
    induction z i with
    | zero => simp
    | succ j ih => rw [Multiset.replicate_succ,Multiset.filter_cons,if_neg pi];exact ih

lemma barrier_window (hy : ∀ i, i<K → y (i+1)≤y i)
    (large : m<BlockTrade.tail K t y)
    (wall : m ≤ z a) (same : ∀ i, a<i → i≤K → z i=y i)
    (aw : a+1≤w) (tw : K-t≤w) : Window m w (countMultiset K z) := by
  intro i _ j hj far
  have jk := member hj
  rw [interior_card z jk]
  by_cases ia : i<a
  · have aj : a+1<j := by omega
    have pos : 0<z j := by
      obtain ⟨x,_,hx⟩ := Multiset.mem_sum.mp hj
      obtain ⟨ne,hj⟩ := Multiset.mem_replicate.mp hx
      change j=x at hj;rw [hj];omega
    have enough : 0<z (a+1) := by
      rw [same (a+1) (by omega) (by omega)]
      rw [same j (by omega) jk] at pos
      exact pos.trans_le (decline hy (by omega) jk)
    have sub : ({a,a+1} : Finset ℕ) ⊆ Ico (i+1) j := by
      intro x hx;simp only [mem_insert,mem_singleton] at hx
      rw [mem_Ico];omega
    have pay := sum_le_sum_of_subset_of_nonneg (f:=z) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp),sum_singleton] at pay
    omega
  · have it : i≤t := by omega
    have e : (∑ v ∈ Ico (i+1) j, z v) = ∑ u ∈ range (j-(i+1)), z (i+1+u) :=
      by
        symm
        apply sum_bij' (fun u _ => i+1+u) (fun v _ => v-(i+1))
        · intro u hu;rw [mem_range] at hu; rw [mem_Ico];omega
        · intro v hv;rw [mem_Ico] at hv;rw [mem_range];omega
        · intro u hu;omega
        · intro v hv;rw [mem_Ico] at hv;omega
        · intros;rfl
    rw [e]
    apply lt_of_lt_of_le large
    unfold BlockTrade.tail
    calc
      _ ≤ ∑ u ∈ range (K-t), z (i+1+u) := by
        apply sum_le_sum;intro u hu
        have := mem_range.mp hu
        rw [same _ (by omega) (by omega)]
        exact decline hy (by omega) (by omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

def without (y : ℕ → ℕ) (m a v : ℕ) := y v/m - if v=a then 1 else 0
def leave (y : ℕ → ℕ) (m a v : ℕ) := y v%m + if v=a then m else 0

lemma without_mono (hy : ∀ i, i<K → y (i+1)≤y i)
    (last : ∀ i, a<i → i≤K → y i<m) :
    ∀ i, i<K → without y m a (i+1)≤without y m a i := by
  intro i ik
  have := Nat.div_le_div_right (c:=m) (hy i ik)
  unfold without
  by_cases e : i=a
  · rw [Nat.div_eq_of_lt (last _ (by omega) ik)];omega
  split_ifs <;> omega

lemma barrier_split (hm : 1≤m) (full : m≤y a) (K : ℕ) :
    countMultiset K y=countMultiset K (leave y m a)+m • countMultiset K (without y m a) := by
  unfold countMultiset
  rw [scale_sum,← sum_add_distrib]
  apply sum_congr rfl;intro i _
  rw [Multiset.nsmul_replicate,← Multiset.replicate_add]
  have e := Nat.mod_add_div (y i) m
  by_cases eq : i=a
  · subst i
    have p : 1≤y a/m := by
      have := Nat.div_le_div_right (c:=m) full
      rwa [Nat.div_self hm] at this
    unfold leave without
    rw [if_pos rfl,if_pos rfl,Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left m p
    rw [mul_one] at this
    congr 1;omega
  · unfold leave without;rw [if_neg eq,if_neg eq,add_zero,Nat.sub_zero,e]

lemma residual_size (ak : a≤K) (f : ℕ → ℕ) :
    (countMultiset K (leave f m a)).card=(countMultiset K (fun i => f i%m)).card+m := by
  rw [multiset_card,multiset_card]
  unfold leave
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (by omega))]

end Reserves
