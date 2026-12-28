import PermFix

namespace OMA.S_half_connected_spanning_subgraphs.PermutationCore
open Finset Equiv

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Arbitrary coefficients on subsets, not necessarily functions of
their sizes. Only the two largest sizes survive. -/
theorem fixed_expansion (c : Finset α → ℤ) :
    ∑ σ : Perm α, orientation σ *
      (∑ S ∈ (univ : Finset α).powerset, if Fixes S σ then c S else 0) =
        c univ + ∑ i : α, c (univ.erase i) := by
  rw [← top_sum c, sum_filter]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  have h : ∀ σ, orientation σ * (if Fixes S σ then c S else 0) =
          (if Fixes S σ then orientation σ else 0) * c S := by
    intro σ
    split <;> simp
  simp only [h,←sum_mul,stabilizer]
  split <;> simp

theorem weighted (F : α → ℤ) (z : ℤ) :
    (∑ σ : Perm α, orientation σ *
      ∏ i, ((if σ i = i then F i else 0) + z)) =
      ∏ i, F i + ∑ i : α, (∏ j ∈ univ.erase i, F j) * z := by
  let c : Finset α → ℤ := fun s => (∏ i ∈ s, F i) * ∏ _i ∈ univ \ s, z
  have he (σ : Perm α) :
      (∏ i, ((if σ i = i then F i else 0) + z)) =
        ∑ S ∈ (univ : Finset α).powerset, if Fixes S σ then c S else 0 := by
    rw [Finset.prod_add]
    apply sum_congr rfl
    intro S _
    by_cases h : Fixes S σ
    · rw [if_pos h]
      unfold c
      congr 1
      exact prod_congr rfl fun i hi => if_pos (h i hi)
    rw [if_neg h]
    unfold Fixes at h
    push Not at h
    obtain ⟨i,hi,hn⟩ := h
    rw [prod_eq_zero hi (by rw [if_neg hn]),zero_mul]
  simp only [he,fixed_expansion]
  have hc (i : α) : univ \ (univ : Finset α).erase i = {i} := by ext; simp
  simp [c,hc]

/-- Integer matrix twice the matching kernel, after aligning the
common labels. F is -1 on matched positions and 0 elsewhere. -/
def kernel (F : α → ℤ) : Matrix α α ℤ :=
  fun i j => (if j = i then F i else 0) + 2

theorem det_kernel (F : α → ℤ) :
    (kernel F).det = ∏ i, F i + ∑ i : α, (∏ j ∈ univ.erase i, F j) * 2 := by
  rw [← single]
  exact weighted F 2

theorem det_full [Nonempty α] :
    (kernel (fun _ : α => -1)).det =
      (-1:ℤ)^(Fintype.card α-1) * (2 * Fintype.card α - 1) := by
  rw [det_kernel]
  simp only [prod_const,card_univ,card_erase_of_mem (mem_univ _),
    sum_const,nsmul_eq_mul]
  have hc := Fintype.card_pos (α := α)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [hk,Nat.succ_sub_one,pow_succ]
  ring

theorem det_one_missing (a : α) :
    (kernel (fun i => if i = a then 0 else -1)).det = 2 * (-1:ℤ)^(Fintype.card α-1) := by
  rw [det_kernel,prod_eq_zero (mem_univ a) (if_pos rfl),zero_add,sum_eq_single a]
  · have he : (∏ j ∈ (univ : Finset α).erase a, if j = a then (0:ℤ) else -1) =
        ∏ _j ∈ (univ : Finset α).erase a, (-1:ℤ) :=
      prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    rw [he,prod_const,card_erase_of_mem (mem_univ _),card_univ,mul_comm]
  · intro b _ hb
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hb,mem_univ _⟩) (if_pos rfl),zero_mul]
  · simp

theorem det_two_missing (F : α → ℤ) (i j : α) (hi : F i = 0) (hj : F j = 0)
    (hne : i ≠ j) : (kernel F).det = 0 :=
  vanishes _ i j hne (fun t => by simp [kernel,hi,hj])

#print axioms fixed_expansion
#print axioms det_full
#print axioms det_one_missing
#print axioms det_two_missing
end OMA.S_half_connected_spanning_subgraphs.PermutationCore
