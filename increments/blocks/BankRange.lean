import BankCount
import BankReserve
import BankWeights

/-!
# Short initial intervals with fewer than m copies per label

A sufficient test for Denewade 2.27, independent of monotonicity.
Liuning Peng with OpenAI Codex.
-/
namespace ExchangeBank
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {a r q l m n c s K D : ℕ} {X : Bag}

theorem packed (hm : 1 ≤ m)
    (size : X.card = n*m) (total : X.sum = c*m) (support : ∀ i ∈ X, i ≤ K)
    (w : ℕ → ℕ) (hw : Monotone w) (pq : 1 ≤ q) (room : m ≤ s*q)
    (bound : ∀ j < l, (j+1)*q+w j ≤ D+1)
    (cover : ∀ i < l, w i ≤ (∑ j ∈ range i, w j)+1)
    (wide : K ≤ ∑ i ∈ range l, w i)
    (stock : ∀ v ≤ D, 8*s ≤ X.count v) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=X := by
  let R := fun i : Fin m => bank D q l (i.val%q) w
  have fit (i : Fin m) (j) (hj : j<l) : j*q+i.val%q+w j ≤ D := by
    have h := bound j hj
    rw [Nat.succ_mul] at h
    have := Nat.mod_lt i.val pq
    omega
  refine reserve (k:=l*2) (b:=l*D) (h:=l*4) (u:=l*(2*D)) hm size total support R
    (fun _ => bank_size w) (fun i => bank_weight w (fit i))
    (fun i => intervals w (fit i) cover wide) ?_
  rw [Multiset.le_iff_count]
  intro v
  rw [Multiset.count_add]
  change (loads D m q l w).count v + (loads D m q l w).count v ≤ X.count v
  have cap := loads_count hw pq room bound v
  by_cases vd : v ≤ D
  · rw [if_pos vd] at cap;have := stock v vd;omega
  · rw [if_neg vd] at cap;omega

/-- Coverage in terms of two parameters. The row class of i is i modulo
2^a. All differences in the first a positions are powers of two. The
last r positions have differences 2^a, 2 * 2^a, ... , r * 2^a. -/
theorem binary_supply (hm : 1 ≤ m) (pos : 0 < r)
    (size : X.card = n*m) (total : X.sum = c*m) (support : ∀ i ∈ X, i ≤ K)
    (room : m ≤ s*2^a)
    (wide : 2*(K+1) ≤ 2^a*(2+r*(r+1)))
    (stock : ∀ v < (a+2*r)*2^a, 8*s ≤ X.count v) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=X := by
  have p : 0 < 2^a := Nat.pow_pos (by decide)
  have h := Nat.mul_pos (show 0 < a+2*r by omega) p
  apply packed (D:=(a+2*r)*2^a-1) (l:=a+r) hm size total support
    (jumps a) (ordered_jumps a) p room
  · intro j hj;have := last_bound pos hj;omega
  · intro i _;exact complete_jumps _ _
  · have := capacity a r;omega
  · intro v hv;exact stock v (by omega)

theorem initial (hm : 1 ≤ m) (pos : 0 < r)
    (room : m ≤ s*2^a) (wide : 2*(K+1) ≤ 2^a*(2+r*(r+1)))
    (inside : (a+2*r)*2^a ≤ K+1) (y : ℕ → ℕ)
    (stock : ∀ v < (a+2*r)*2^a, 8*s ≤ y v)
    (mass : ∑ v ∈ range (K+1), y v = n*m)
    (wt : ∑ v ∈ range (K+1), v*y v = c*m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  have val : (countMultiset K y).sum=c*m := by
    rw [countMultiset,Multiset.sum_sum,← wt]
    simp only [Multiset.sum_replicate,smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  apply binary_supply hm pos ((Reserves.multiset_card K y).trans mass) val
    (fun _ h => Reserves.member h) room wide
  intro v hv
  apply (stock v hv).trans
  rw [countMultiset,Multiset.count_sum']
  apply le_trans _ (single_le_sum (fun i _ => Nat.zero_le
    ((Multiset.replicate (y i) i).count v)) (mem_range.mpr (show v<K+1 by omega)))
  simp
end ExchangeBank
