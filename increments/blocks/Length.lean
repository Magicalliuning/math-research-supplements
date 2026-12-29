import Padding

/-!
A cardinality bound from the stock of small entries.
Liuning Peng with OpenAI Codex.
-/
namespace PositiveBlocks
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {c n K m : ℕ}

def shortage (h : ℕ) : Bag →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun v => h-v))

lemma shortage_formula (h K : ℕ) (y : ℕ → ℕ) :
    shortage h (band K y) = ∑ i ∈ range K, y (i+1) * (h-(i+1)) := by
  unfold band
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change ((Multiset.replicate (y (i+1)) (i+1)).map (fun v => h-v)).sum = _
  simp [Multiset.sum_replicate,smul_eq_mul]

lemma row_bound (s : Bag) (h : ℕ) : s.card * h ≤ s.sum + shortage h s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v S ih =>
    have e : shortage h {v} = h-v := by
      change (({v} : Multiset ℕ).map (fun x => h-x)).sum = _
      simp
    rw [Multiset.card_cons,Nat.succ_mul,← Multiset.singleton_add,Multiset.sum_add,
      Multiset.sum_singleton,map_add,e]
    omega

lemma quadratic (h : ℕ) {y : ℕ → ℕ} (cap : ∀ i, 1 ≤ i → i ≤ K → y i ≤ 2) :
    shortage h (band K y) ≤ h*(h-1) := by
  rw [shortage_formula]
  let f := fun i => 2*(h-(i+1))
  have le : ∑ i ∈ range K, y (i+1) * (h-(i+1)) ≤ ∑ i ∈ range K, f i := by
    apply sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_right _ (cap _ (by omega) (mem_range.mp hi))
  have eq : (∑ i ∈ range h, f i) = h*(h-1) := by
    have e : ∑ i ∈ range h, (f i + f (h-1-i)) = ∑ _i ∈ range h, 2*(h-1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      dsimp [f]; omega
    rw [sum_add_distrib,sum_range_reflect, sum_const,card_range,smul_eq_mul] at e
    rw [show h*(2*(h-1)) = 2*(h*(h-1)) by ring] at e
    omega
  refine le.trans ?_
  rw [← eq]
  rcases le_total K h with kh|hk
  · exact sum_le_sum_of_subset_of_nonneg (range_mono kh) (fun _ _ _ => Nat.zero_le _)
  · refine le_of_eq (sum_subset (range_mono hk) ?_).symm
    intro i _ hi
    simp only [mem_range] at hi
    dsimp [f]; omega

theorem pad_by_stock {y : ℕ → ℕ} (pack : Pack c (band K y)) (pos : 0 < c)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (h : ℕ) (room : c + shortage h (band K y) < (n+1)*h) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  obtain ⟨f,hf,ef⟩ := pack.index pos ((weight_total K y).trans wt)
  have size (i) : (f i).card ≤ n := by
    have e := row_bound (f i) h
    have le : shortage h (f i) ≤ shortage h (band K y) := by
      rw [← ef,map_sum]
      exact single_le_sum (f:=fun j => shortage h (f j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hf] at e
    by_contra! bad
    have : (n+1)*h ≤ (f i).card*h := Nat.mul_le_mul_right h bad
    omega
  let z := fun i => n-(f i).card
  have total : ∑ i, z i = y 0 := by
    have eq : (∑ i, z i)+(band K y).card = n*m := by
      rw [← ef,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (size i)
        _ = _ := by simp [mul_comm]
    have := (mass_total K y).trans mass
    omega
  refine ⟨fun i => f i + Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate]
    exact Nat.add_sub_of_le (size i)
  · intro v hv
    rcases Multiset.mem_add.mp hv with hv|hv
    · have he : v ∈ band K y := by rw [← ef]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (band_mem he).2
    · have := (Multiset.mem_replicate.mp hv).2
      omega
  · simp [Multiset.sum_replicate,hf]
  · rw [sum_add_distrib,ef,Fill.pool,total,split]

end PositiveBlocks
