import HighRows

/-! A finite family of sets with no large common intersections has
few indices that overlap a given member by a prescribed proportion. -/
namespace OMA.S_half_connected_spanning_subgraphs.Pattern
open Finset
open scoped Classical
variable {n p q L : ℕ} {I : Finset (Fin n)} {S : Fin n → Finset (Fin n)}

def common (S : Fin n → Finset (Fin n)) (J : Finset (Fin n)) :=
  univ.filter (fun x => ∀ i ∈ J, x ∈ S i)

def Light (S : Fin n → Finset (Fin n)) (I : Finset (Fin n)) (p : ℕ) :=
  ∀ J ⊆ I, p ≤ J.card → ∀ x ∈ J, I.card*2^I.card*(common S J).card ≤ (S x).card

def column (S : Fin n → Finset (Fin n)) (I : Finset (Fin n)) (x : Fin n) :=
  I.filter (fun i => x ∈ S i)

def frequent (S : Fin n → Finset (Fin n)) (I : Finset (Fin n)) (p : ℕ) :=
  univ.filter (fun x => p ≤ (column S I x).card)

theorem frequent_bound (h : Light S I p) {x : Fin n} (hx : x ∈ I) :
    I.card*((S x).filter (fun y => y ∈ frequent S I p)).card ≤ (S x).card := by
  let family := I.powerset.filter (fun J => p ≤ J.card ∧ x ∈ J)
  have he : (S x).filter (fun y => y ∈ frequent S I p) ⊆ family.biUnion (common S) := by
    intro y hy
    obtain ⟨hy',hh⟩ := mem_filter.mp hy
    have h1 : column S I y ⊆ I := filter_subset _ _
    exact mem_biUnion.mpr ⟨column S I y,
      mem_filter.mpr ⟨mem_powerset.mpr h1,(mem_filter.mp hh).2,mem_filter.mpr ⟨hx,hy'⟩⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hi).2⟩⟩
  have h2 : family.card ≤ 2^I.card := by
    rw [← card_powerset]
    exact card_le_card (filter_subset _ _)
  let z := I.card*2^I.card
  have hp : 0 < z := Nat.mul_pos (card_pos.mpr ⟨x,hx⟩) (Nat.two_pow_pos _)
  have hm (J) (hJ : J ∈ family) : (common S J).card ≤ (S x).card/z := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm]
    exact h J (mem_powerset.mp (mem_filter.mp hJ).1) (mem_filter.mp hJ).2.1 x
      (mem_filter.mp hJ).2.2
  have hb := (card_le_card he).trans (card_biUnion_le_card_mul family (common S) _ hm)
  apply (Nat.mul_le_mul_left I.card (hb.trans (Nat.mul_le_mul_right _ h2))).trans
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

lemma count_both (S : Fin n → Finset (Fin n)) (I A : Finset (Fin n)) :
    (∑ j ∈ I, (A ∩ S j).card) = ∑ x ∈ A, (column S I x).card := by
  have hw (j) : (A ∩ S j).card = ∑ x ∈ A, if x ∈ S j then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    exact congrArg Finset.card (by ext x;simp)
  simp_rw [hw]
  rw [sum_comm]
  simp only [column,sum_boole,Nat.cast_id]

theorem sum_overlap (h : Light S I p) {i : Fin n} (hi : i ∈ I) :
    let A := S i;
    (∑ j ∈ I, (A ∩ S j).card) ≤ (p+1)*A.card := by
  let A := S i
  dsimp only
  let F := frequent S I p
  have cap (x : Fin n) : (column S I x).card ≤ p + (if x ∈ F then I.card else 0) := by
    split
    · exact (card_le_card (filter_subset _ _)).trans (Nat.le_add_left _ _)
    next hn =>
      have hh : ¬ p ≤ (column S I x).card := fun hv => hn (mem_filter.mpr ⟨mem_univ _,hv⟩)
      omega
  have he : I.card*(A.filter (fun x => x∈F)).card ≤ A.card := frequent_bound h hi
  rw [count_both,add_mul,one_mul]
  apply (sum_le_sum (fun x _ => cap x)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,
    mul_comm (S i).card p,mul_comm _ I.card]
  exact Nat.add_le_add_left he _

def heavy (S : Fin n → Finset (Fin n)) (I : Finset (Fin n)) (L : ℕ) (x : Fin n) :=
  I.filter (fun y => (S x).card < L*(S x ∩ S y).card)

theorem heavy_bound (h : Light S I p) (x : Fin n) (hx : x ∈ I)
    (hp : 0 < (S x).card) (L : ℕ) :
    (heavy S I L x).card ≤ L*(p+1) := by
  let T := heavy S I L x
  have ht : T ⊆ I := filter_subset _ _
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _ ∈ T, (S x).card := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ y ∈ T, L*(S x ∩ S y).card := sum_le_sum (fun y hy => (mem_filter.mp hy).2.le)
    _ ≤ ∑ y ∈ I, L*(S x ∩ S y).card :=
      sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact Nat.mul_le_mul_left _ (sum_overlap h hx)

#print axioms frequent_bound
#print axioms sum_overlap
#print axioms heavy_bound
end OMA.S_half_connected_spanning_subgraphs.Pattern
