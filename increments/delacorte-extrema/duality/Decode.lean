import Original
noncomputable section
namespace DelacorteSparse
open Finset Matrix
open scoped Classical
variable {P R : Type} [Fintype P] [Fintype R]
  {w : P → R → ℤ} {t : ℚ} {y : Row P R → ℚ}

theorem marginals (c : Certificate (array P R) (rhs w t) y) :
    0 < y none ∧ (∀ i, (∑ j, y (some (i,j))) = y none) ∧
      ∀ j, (∑ i, y (some (i,j))) = y none := by
  have left (i : P) : (∑ j : R, y (some (i,j))) = y none := by
    have q := congrFun c.2.1 (.inl i)
    simp only [mulVec,dotProduct,Fintype.sum_option,Fintype.sum_prod_type,
      transpose_apply,array,of_apply,entry,ite_mul,one_mul,zero_mul,neg_one_mul,Pi.zero_apply] at q
    rw [sum_comm] at q
    simp only [Fintype.sum_ite_eq'] at q
    linarith
  refine ⟨?_,left,?_⟩
  · have p : 0 ≤ y none := c.1 none
    by_contra! h
    have z := le_antisymm h p
    have e : y = 0 := by
      funext r
      rcases r with _|⟨i,j⟩
      · exact z
      have u : y (some (i,j)) ≤ ∑ a, y (some (i,a)) :=
        single_le_sum (f := fun a => y (some (i,a))) (fun _ _ => c.1 _) (mem_univ j)
      rw [left,z] at u
      exact le_antisymm u (c.1 _)
    have q := c.2.2.1
    rw [e,dotProduct_zero] at q
    exact lt_irrefl _ q
  intro j
  have q := congrFun c.2.1 (.inr j)
  simp only [mulVec,dotProduct,Fintype.sum_option,Fintype.sum_prod_type,transpose_apply,
    array,of_apply,entry,ite_mul,one_mul,zero_mul,neg_one_mul,Pi.zero_apply,
    Fintype.sum_ite_eq'] at q
  linarith

theorem decoding (e : P ≃ R) (c : Certificate (array P R) (rhs w t) y)
    (small : suppSize y = Fintype.card P + 1) :
    ∃ f : P ≃ R, (∀ i j, y (some (i,j)) ≠ 0 ↔ f i = j) ∧
      y = y none • witness f ∧ t < (↑(∑ i, w i (f i)) : ℚ) := by
  obtain ⟨pos,L,Q⟩ := marginals c
  have row (i : P) : ∃ j : R, y (some (i,j)) ≠ 0 := by
    by_contra! wrong; have h := L i; simp [wrong] at h; linarith
  choose f active using row
  let enc : Option P → Row P R := Option.map (fun i => (i,f i))
  have inj : Function.Injective enc := by
    rintro (_|i) (_|j) <;> simp [enc]
    exact fun h _ => h
  let nz := univ.filter (fun r => y r ≠ 0)
  have sub : univ.image enc ⊆ nz := by
    intro r hr
    obtain ⟨a,_,rfl⟩ := mem_image.mp hr
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    cases a with
    | none => exact pos.ne'
    | some i => exact active i
  have all : univ.image enc = nz := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective univ inj,card_univ,Fintype.card_option]
    exact small.le
  have iff (i : P) (j : R) : y (some (i,j)) ≠ 0 ↔ f i = j := by
    constructor
    · intro p
      have mem : some (i,j) ∈ nz := mem_filter.mpr ⟨mem_univ _,p⟩
      rw [← all] at mem
      obtain ⟨a,_,ha⟩ := mem_image.mp mem
      cases a with
      | none => contradiction
      | some z =>
        change some (z, f z) = some (i,j) at ha
        obtain ⟨rfl,h⟩ := Prod.mk.inj (Option.some.inj ha)
        exact h
    rintro rfl
    exact active i
  have onto : Function.Surjective f := by
    intro j
    by_contra! h
    have b (i) : y (some (i,j)) = 0 := by_contradiction (fun p => h i ((iff i j).mp p))
    have w := Q j
    simp [b] at w;linarith
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,Fintype.card_congr e⟩
  let g := Equiv.ofBijective f bij
  have scale : y = y none • witness g := by
    funext r
    rcases r with _|⟨i,j⟩
    · change y none = y none * 1; ring
    change y (some (i,j)) = y none * (if f i = j then 1 else 0)
    split
    · rename_i h
      rw [mul_one,← L i]
      symm
      refine sum_eq_single j ?_ (by simp)
      intro k _ kj
      by_contra p
      exact kj (((iff _ _).mp p).symm.trans h)
    · rename_i h
      rw [mul_zero]; by_contra p;exact h ((iff i j).mp p)
  refine ⟨g,iff,scale,?_⟩
  have q := c.2.2.1
  rw [scale,dotProduct_smul,dot_witness,smul_eq_mul] at q
  simp only [rhs,sum_neg_distrib,← Int.cast_sum] at q
  have neg := neg_of_mul_neg_right q pos.le
  linarith

/-- Every support-minimal obstruction itself spells out a higher-scoring
board. Thus no second combinatorial optimization is needed to decode it. -/
theorem read_board {n : ℕ} {x : Core n → Cells n} (inj : Function.Injective x) (T : ℕ)
    (y : Row (Rest n) (Holes x) → ℚ)
    (c : Certificate (array (Rest n) (Holes x)) (rhs (profit x) (budget (fixedPart x) T)) y)
    (k : suppSize y = Fintype.card (Rest n) + 1) :
    ∃ f : Rest n ≃ Holes x, (∀ i j, y (some (i,j)) ≠ 0 ↔ f i = j) ∧
      2*((T:ℤ)+1) ≤ fixedPart x + 2 * ∑ i, profit x i (f i) := by
  obtain ⟨e⟩ := holes_equiv x inj
  obtain ⟨f,hit,_,gt⟩ := decoding e c k
  exact ⟨f,hit, le_of_not_gt (fun q => gt.not_ge ((cutoff _ _ _).mp q))⟩
end DelacorteSparse
#check DelacorteSparse.read_board
#print axioms DelacorteSparse.decoding
#print axioms DelacorteSparse.read_board
