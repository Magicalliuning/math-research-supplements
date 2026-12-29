import Inventory

/-!
An exact projection to the entries of value at least three.
Liuning Peng, with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace Fill

def big : Multiset ℕ →+ Multiset ℕ :=
  { toFun := Multiset.filter (fun i => 3 ≤ i)
    map_zero' := by simp
    map_add' := by intros; simp }

lemma split_low (s : Multiset ℕ) :
    low (ct 0 s) (ct 1 s) (ct 2 s) + big s = s := by
  induction s using Multiset.induction_on with
  | empty => simp [low]
  | cons i s ih =>
    rw [← Multiset.singleton_add,map_add,map_add,map_add,map_add,ct_single,ct_single,ct_single]
    have e : big {i} = if 3 ≤ i then {i} else 0 := by
      change Multiset.filter (fun j => 3 ≤ j) (i ::ₘ 0) = _
      rw [Multiset.filter_cons]
      simp
    rw [e]
    refine Eq.trans ?_ (congrArg (fun w => ({i} : Multiset ℕ) + w) ih)
    unfold low
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega with rfl|rfl|rfl|hi
    · simp [Multiset.replicate_add,add_assoc]
    · simp [Multiset.replicate_add,add_assoc]
    · simp [Multiset.replicate_add,add_assoc]
    · simp only [if_pos hi,if_neg (show 0 ≠ i by omega),if_neg (show 1 ≠ i by omega),
        if_neg (show 2 ≠ i by omega),zero_add]
      ac_rfl

lemma ct_all {K v : ℕ} (y : ℕ → ℕ) (hv : v ≤ K) :
    ct v (countMultiset K y) = y v := by
  unfold countMultiset
  rw [map_sum]
  have rep (w r : ℕ) : ct v (Multiset.replicate r w) = if w = v then r else 0 :=
    Multiset.count_replicate v w r
  simp only [rep,sum_ite_eq',mem_range,if_pos (show v < K+1 by omega)]

lemma totals {k m n c : ℕ} (y : ℕ → ℕ)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m) :
    y 0+y 1+y 2+(high k y).card = n*m ∧
    y 1+2*y 2+(high k y).sum = c*m := by
  rw [show k+2+1 = 3+k by omega,sum_range_add] at mass wt
  rw [high_card,high_sum]
  constructor
  · simpa [sum_range_succ] using mass
  · simpa [sum_range_succ] using wt

lemma heavy {s : Multiset ℕ} (h : ∀ v ∈ s, 3 ≤ v) :
    3*s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    have hi := h i (by simp)
    have h' := ih (fun v hv => h v (by simp [hv]))
    rw [Multiset.card_cons,Multiset.sum_cons]
    omega

lemma spare {k m n c : ℕ} {y : ℕ → ℕ} (t : Fin m → Multiset ℕ)
    (ht : ∑ i, t i = high k y)
    (hs : ∀ i, (t i).sum ≤ c)
    (hc : c ≤ 2*n ∨ ∀ i, c + 2*(t i).card ≤ 2*n+(t i).sum) :
    ∀ i, (t i).card ≤ n ∧ c-(t i).sum ≤ 2*(n-(t i).card) := by
  intro i
  have hw := hs i
  rcases hc with h|h
  · have hi : 3*(t i).card ≤ (t i).sum := by
      apply heavy
      intro v hv
      have hmem : v ∈ high k y := by
        rw [← ht]
        exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (high_mem hmem).1
    omega
  · have := h i
    omega

lemma free_zero {k m n c : ℕ} {y : ℕ → ℕ} (t : Fin m → Multiset ℕ)
    (ht : ∑ i, t i = high k y) (hs : ∀ i, (t i).sum ≤ c)
    (hc : c ≤ n)
    (mass : y 0+y 1+y 2+(high k y).card = n*m)
    (wt : y 1+2*y 2+(high k y).sum = c*m) :
    (∑ i, ((n-(t i).card)-(c-(t i).sum))) ≤ y 0 := by
  have row (i) : (n-(t i).card)-(c-(t i).sum) + (t i).card + c = n+(t i).sum := by
    have hi : 3*(t i).card ≤ (t i).sum := by
      apply heavy
      intro v hv
      have hmem : v ∈ high k y := by
        rw [← ht]
        exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (high_mem hmem).1
    have := hs i
    omega
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => row i)
  simp only [sum_add_distrib,← Multiset.card_sum,← Multiset.sum_sum,ht,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul] at eq
  rw [mul_comm m c,mul_comm m n] at eq
  omega

theorem project {k m n c : ℕ} (y : ℕ → ℕ)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m) :
    (∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n (k+2) c (B i)) ∧
      ∑ i, B i = countMultiset (k+2) y) ↔
    ∃ t : Fin m → Multiset ℕ, ∑ i, t i = high k y ∧
      (∀ i, (t i).sum ≤ c) ∧
      (∑ i, (c-(t i).sum)%2) ≤ y 1 ∧
      (n < c → (∑ i, ((n-(t i).card)-(c-(t i).sum))) ≤ y 0) ∧
      (2*n < c → ∀ i, c+2*(t i).card ≤ 2*n+(t i).sum) := by
  constructor
  · rintro ⟨B,hB,cover⟩
    let t := fun i => big (B i)
    have count (v) (hv : v ≤ k+2) : (∑ i, ct v (B i)) = y v := by
      rw [← map_sum,cover,ct_all y hv]
    have total : ∑ i, t i = high k y := by
      have e := split_low (countMultiset (k+2) y)
      rw [ct_all y (by omega),ct_all y (by omega),ct_all y (by omega)] at e
      unfold t
      rw [← map_sum,cover]
      exact add_left_cancel (e.trans (expand k y).symm)
    have rows (i) :
        ct 0 (B i)+ct 1 (B i)+ct 2 (B i)+(t i).card = n ∧
        ct 1 (B i)+2*ct 2 (B i)+(t i).sum = c := by
      have nc := congrArg Multiset.card (split_low (B i))
      have sc := congrArg Multiset.sum (split_low (B i))
      simp only [low,Multiset.card_add,Multiset.card_replicate,(hB i).1] at nc
      simp only [low,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,
        mul_zero,mul_one,zero_add,(hB i).2.2] at sc
      exact ⟨nc,by unfold t; omega⟩
    refine ⟨t,total,fun i => by have := rows i; omega,?_,?_,?_⟩
    · rw [← count 1 (by omega)]
      exact sum_le_sum fun i _ => by have := rows i; omega
    · intro _
      rw [← count 0 (by omega)]
      exact sum_le_sum fun i _ => by have := rows i; omega
    · intro _ i
      have := rows i
      omega
  · rintro ⟨t,ht,hs,odd,zero,cap⟩
    have bound := spare t ht hs ((le_or_gt c (2*n)).imp_right cap)
    obtain ⟨M,W⟩ := totals y mass wt
    exact finish t ht (expand k y) (fun i => (bound i).1) hs M W
      (fun i => (bound i).2) ((le_or_gt c n).elim (fun h => free_zero t ht hs h M W) zero) odd
end Fill
