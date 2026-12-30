import TailTrade
import Prescribed
/-!
Length bounds from an upper tail of the positive inventory.
Liuning Peng with OpenAI Codex.
-/
namespace BlockTrade
open Finset OMA.S_finance_monotone_count_vector_blocks
open PositiveBlocks (band Down band_mem)
variable {K c n m t : ℕ}

def tail (K t : ℕ) (y : ℕ → ℕ) := ∑ i ∈ range (K-t), y (t+i+1)

lemma spill_eq (tk : t≤K) (y : ℕ → ℕ) :
    spill t (band K y) = ∑ i ∈ range (K-t), (i+1)*y (t+i+1) := by
  let f i := y (i+1)*(i+1-t)
  have e : spill t (band K y) = ∑ i ∈ range K, f i := by
    rw [band,map_sum]
    apply sum_congr rfl;intro i _
    change ((Multiset.replicate (y (i+1)) (i+1)).map (fun v=>v-t)).sum = _
    simp [Multiset.sum_replicate,smul_eq_mul,f]
  have zero : (∑ i ∈ range t, f i)=0 := by
    apply sum_eq_zero;intro i hi
    unfold f;rw [Nat.sub_eq_zero_of_le (show i+1≤t from mem_range.mp hi),mul_zero]
  have car : (∑ i ∈ range K, f i) = ∑ i ∈ range (K-t), f (t+i) := by
    conv_lhs => arg 1;rw [← Nat.add_sub_of_le tk]
    rw [sum_range_add,zero,zero_add]
  rw [e,car]
  apply sum_congr rfl;intro i _
  unfold f;rw [show t+i+1-t=i+1 by omega,mul_comm]

lemma tail_price (tk : t≤K) (y : ℕ → ℕ) (down : Down K y) :
    2*spill t (band K y) ≤ (K-t+1)*tail K t y := by
  let l := K-t
  let f i := y (t+i+1)
  let g i := (i+1)*f i
  have cmp (i j : ℕ) (ij : i≤j) (e : i+j+1=l) :
      g i + g j ≤ j*f i+f i+i*f j+f j := by
    have rev : f j ≤ f i := down _ _ (by omega) (by omega) (by unfold l at e;omega)
    have s := Nat.mul_le_mul_left (j-i) rev
    have p := congrArg (fun k => k*f i) (show j-i+i=j by omega)
    have q := congrArg (fun k => k*f j) (show j-i+i=j by omega)
    unfold g;nlinarith only [s,p,q]
  have pair (i : ℕ) (hi : i ∈ range l) :
      2*(g i+g (l-1-i)) ≤ (l+1)*(f i+f (l-1-i)) := by
    let j := l-1-i
    have e : i+j+1=l := by unfold j;have := mem_range.mp hi;omega
    change 2*(g i+g j) ≤ (l+1)*(f i+f j)
    rw [← e]
    rcases le_total i j with ij|ji
    · have h := cmp i j ij e
      unfold g at *;nlinarith only [h]
    · have h := cmp j i ji (by omega)
      unfold g at *;nlinarith only [h]
  have h := sum_le_sum pair
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,sum_range_reflect,
      sum_range_reflect] at h
  rw [spill_eq tk]
  change 2*(∑ i ∈ range l, g i) ≤ (l+1)*(∑ i ∈ range l, f i)
  nlinarith only [h]

theorem tail_test (pt : 1≤t) (pk : 1 ≤ K) (kc : K ≤ c)
    (y : ℕ → ℕ) (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (room : t*m + spill t (band K y) < y 0 + 2*m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w := (PositiveBlocks.weight_total K y).trans wt
  have amount := (PositiveBlocks.mass_total K y).trans mass
  have pc : 0<c := by omega
  obtain ⟨F,hF,eF⟩ := ((PositiveBlocks.positive_all c pc).small kc y down
    (dvd_of_mul_right_eq m w.symm)).index pc w
  obtain ⟨G,hG,eG,size⟩ := tail_lengths pt (fun _ hx => (band_mem hx).1) F hF eF amount room
  let z := fun i => n-(G i).card
  have total : ∑ i, z i = y 0 := by
    have eq : (∑ i, z i)+(band K y).card = n*m := by
      rw [← eG,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (size i)
        _ = _ := by simp [mul_comm]
    omega
  refine ⟨fun i => G i + Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate]
    exact Nat.add_sub_of_le (size i)
  · intro v hv
    rcases Multiset.mem_add.mp hv with hv|hv
    · have vg : v ∈ band K y := by
        rw [← eG];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (band_mem vg).2
    · have := (Multiset.mem_replicate.mp hv).2;omega
  · simp [Multiset.sum_replicate,hG]
  · rw [sum_add_distrib,eG,Fill.pool,total,PositiveBlocks.split]

theorem top_test (hm : 1≤m) (pt : 1≤t) (tk : t≤K) (kc : K≤c)
    (y : ℕ → ℕ) (down : Down K y)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (few : tail K t y ≤ m) (high : K+t ≤ 2*(y 0/m)+2) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i=countMultiset K y := by
  apply tail_test pt (by omega) kc y (fun i pi ik => down i _ pi (by omega) ik) mass wt
  have h := (tail_price tk y down).trans (Nat.mul_le_mul_left _ few)
  have u := Nat.mul_le_mul_right m (show 2*t+(K-t+1) ≤ 2*(y 0/m)+3 by omega)
  nlinarith only [u,h,Nat.div_mul_le_self (y 0) m,hm]
end BlockTrade
