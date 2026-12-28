import Mathlib.Tactic

/- Local verification of the matching inequality, summation and
cell arithmetic. The graph decomposition is in the written note. -/
namespace JointChoice
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem charge {E : Type*} [DecidableEq E] (M L R Z : Finset E)
    (hm : M ⊆ L ∪ R) (hz : Z ⊆ L ∪ R) (sep : Disjoint M Z) :
    M.card + Z.card ≤ L.card + R.card := by
  rw [← card_union_of_disjoint sep]
  exact (card_le_card (union_subset hm hz)).trans (card_union_le _ _)

/-- M consists of omitted bases. A and B record the arms purchased
at a fixed third-part vertex. X and Y index demanded diagonal pairs
whose respective hub edges are absent. -/
theorem tag_bound (M : Finset (ι × ι)) (A B X Y : Finset ι)
    (touch : ∀ p ∈ M, p.1 ∈ A ∨ p.2 ∈ B)
    (diag : ∀ i ∈ X ∪ Y, (i,i) ∈ M)
    (spoke : ∀ i ∈ X, ∀ j ∈ Y, (i,j) ∉ M) :
    M.card + min X.card Y.card ≤ Fintype.card ι * (A.card + B.card) := by
  let L := A ×ˢ (univ : Finset ι)
  let R := (univ : Finset ι) ×ˢ B
  have hm : M ⊆ L ∪ R := by
    rintro ⟨u,v⟩ h
    simpa [L,R] using touch (u,v) h
  have total : L.card + R.card = Fintype.card ι * (A.card + B.card) := by
    simp only [L,R,card_product,card_univ]
    ring
  rw [← total]
  by_cases h : ∃ i ∈ X, i ∈ A
  · obtain ⟨i,hi,ha⟩ := h
    let Z := ({i} : Finset ι) ×ˢ Y
    have hz : Z ⊆ L ∪ R := by
      rintro ⟨u,v⟩ hu
      obtain ⟨rfl,_⟩ := (show u = i ∧ v ∈ Y by simpa only [Z,mem_product,mem_singleton] using hu)
      exact mem_union_left _ (mem_product.mpr ⟨ha,mem_univ _⟩)
    have sep : Disjoint M Z := by
      apply disjoint_left.mpr
      rintro ⟨u,v⟩ hu hv
      obtain ⟨rfl,hv'⟩ := (show u = i ∧ v ∈ Y by simpa only [Z,mem_product,mem_singleton] using hv)
      exact spoke _ hi v hv' hu
    have r := charge M L R Z hm hz sep
    have sz : Z.card = Y.card := by simp [Z]
    omega
  by_cases g : ∃ j ∈ Y, j ∈ B
  · obtain ⟨j,hj,hb⟩ := g
    let Z := X ×ˢ ({j} : Finset ι)
    have hz : Z ⊆ L ∪ R := by
      rintro ⟨u,v⟩ hu
      obtain ⟨_,rfl⟩ := (show u ∈ X ∧ v = j by simpa only [Z,mem_product,mem_singleton] using hu)
      exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,hb⟩)
    have sep : Disjoint M Z := by
      apply disjoint_left.mpr
      rintro ⟨u,v⟩ hu hv
      obtain ⟨hu',rfl⟩ := (show u ∈ X ∧ v = j by simpa only [Z,mem_product,mem_singleton] using hv)
      exact spoke u hu' _ hj hu
    have r := charge M L R Z hm hz sep
    have sz : Z.card = X.card := by simp [Z]
    omega
  have xb : X ⊆ B := by
    intro i hi
    exact (touch (i,i) (diag i (mem_union_left _ hi))).resolve_left
      (fun ha => h ⟨i,hi,ha⟩)
  have ya : Y ⊆ A := by
    intro i hi
    exact (touch (i,i) (diag i (mem_union_right _ hi))).resolve_right
      (fun hb => g ⟨i,hi,hb⟩)
  have both : A ×ˢ B ⊆ L ∩ R := by
    rintro ⟨u,v⟩ hu
    obtain ⟨ha,hb⟩ := mem_product.mp hu
    exact mem_inter.mpr ⟨mem_product.mpr ⟨ha,mem_univ _⟩,
       mem_product.mpr ⟨mem_univ _,hb⟩⟩
  have bound : min X.card Y.card ≤ (A ×ˢ B).card := by
    rw [card_product]
    have xl := card_le_card xb
    have yl := card_le_card ya
    by_cases z : A.card = 0
    · omega
    have hmul : B.card ≤ A.card * B.card :=
      le_mul_of_one_le_left' (by omega)
    omega
  have mcount := card_le_card hm
  have count := bound.trans (card_le_card both)
  have overlap := card_union_add_card_inter L R
  omega

theorem sum_tags (d m count : ℕ) (pos : 0 < d) (arms : Fin d → ℕ)
    (hyp : ∀ z, m + count ≤ d * arms z) :
    m + count ≤ ∑ z, arms z := by
  have H := Finset.sum_le_sum (s := (univ : Finset (Fin d)))
    (f := fun _ => m + count) (g := fun z => d * arms z) (fun z _ => hyp z)
  rw [← Finset.mul_sum] at H
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at H
  exact Nat.le_of_mul_le_mul_left H pos

theorem add_bases (d m count a : ℕ) (hm : m ≤ d*d)
    (h : m+count ≤ a) : d*d + count ≤ d*d-m+a := by omega

theorem cell_value (r : ℕ) : max 4 (r+2) = 4 + (r-2) := by omega

theorem paired_row (n : ℕ) (h : n ≤ 4) :
    n-2 + (4-n-2) = (if n = 2 then 0 else 1 + (if n=0 ∨ n=4 then 1 else 0)) := by
  split_ifs <;> omega

theorem mixed_triple (n : ℕ) (h : n ≤ 3) :
    n-2 + (3-n-2) = (if n=0 ∨ n=3 then 1 else 0) := by split_ifs <;> omega

theorem twist (a b : ℤ) (hb : b = -1 ∨ b = 1) :
    a+b ≠ a-b := by omega

theorem path_sums (s : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, s i = s (i+1)) :
    s 0 = s n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ih (fun i hi => h i (by omega))).trans (h n (by omega))

theorem residual_tight (cells packed : ℕ) :
    2*(2*cells+packed)=4*cells+2*packed := by omega

end JointChoice
#print axioms JointChoice.charge
#print axioms JointChoice.tag_bound
#print axioms JointChoice.sum_tags
#print axioms JointChoice.add_bases
#print axioms JointChoice.cell_value
#print axioms JointChoice.paired_row
#print axioms JointChoice.mixed_triple
#print axioms JointChoice.twist
#print axioms JointChoice.path_sums
#print axioms JointChoice.residual_tight
