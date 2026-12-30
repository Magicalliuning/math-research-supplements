import DelacorteRadialBound

/-! Extra charges for disjoint pairs of labels. The matching condition prevents charging
a label's unused price more than once. -/
namespace DelacorteRadialBound

private theorem image_sum {ι α : Type*} [Fintype ι] [DecidableEq α] (e : ι ↪ α) (f : α → ℤ) :
    (∑ i, f (e i)) = ∑ a ∈ Finset.univ.map e, f a := (Finset.sum_map _ _ _).symm

theorem paired {J : Type*} [Fintype J] (n cap : ℕ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (div : J ↪ ℕ) (left right : J ↪ Label n) (extra : J → ℤ)
    (sizes : ∀ d ∈ Finset.range (n*n+1), (group n d).card = n*n/d)
    (prices : ∀ i c, weight n i * radius n c ≤ row i + col c)
    (cover : Finset.univ.map div ⊆ Finset.range (n*n+1))
    (disjoint : Disjoint (Finset.univ.map left) (Finset.univ.map right))
    (members : ∀ j, group n (div j) = {left j, right j})
    (active : ∀ j, 1 < n*n/(div j))
    (cost : ∀ j a b, extra j + parityCharge n (div j) ≤
      (row (left j) + col a - weight n (left j)*radius n a) +
      (row (right j) + col b - weight n (right j)*radius n b) +
      ((div j).totient : ℤ) * ((coord n a.1 + coord n b.1)^2 + (coord n a.2 + coord n b.2)^2))
    (total : (∑ i, row i) + (∑ c, col c) -
      ((∑ d ∈ Finset.range (n*n+1), parityCharge n d) + ∑ j, extra j) < 4*((cap : ℤ)+1)) :
    OMA.S_oeis_a261177.a n ≤ cap := by
  apply with_deduction n cap row col _ sizes _ total
  intro p
  let slack (i : Label n) := row i + col (p i) - weight n i * radius n (p i)
  let surplus (d : ℕ) := penalty n p d - parityCharge n d
  have sn (i : Label n) : 0 ≤ slack i := sub_nonneg.mpr (prices i (p i))
  have pn (d : ℕ) (hd : d ∈ Finset.range (n*n+1)) : 0 ≤ surplus d :=
    sub_nonneg.mpr (parity_le n d p (sizes d hd))
  have neq (j : J) : left j ≠ right j := by
    intro h
    apply Finset.disjoint_left.mp disjoint (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩)
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ j,h.symm⟩
  have item (j : J) : extra j ≤ (slack (left j) + slack (right j)) + surplus (div j) := by
    have h := cost j (p (left j)) (p (right j))
    unfold surplus penalty
    rw [if_pos (active j), members j, Finset.sum_pair (neq j), Finset.sum_pair (neq j)]
    dsimp only [slack]
    linarith only [h]
  have grouped := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => item j)
  simp only [Finset.sum_add_distrib] at grouped
  rw [image_sum left slack, image_sum right slack, image_sum div surplus,
      ← Finset.sum_union disjoint] at grouped
  have labels := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map left ∪ Finset.univ.map right)) (fun i _ _ => sn i)
  have divisors := Finset.sum_le_sum_of_subset_of_nonneg cover (fun d hd _ => pn d hd)
  have all := le_trans grouped (add_le_add labels divisors)
  simp only [surplus,Finset.sum_sub_distrib] at all
  change _ ≤ (∑ i, slack i) + _
  linarith only [all]

end DelacorteRadialBound
