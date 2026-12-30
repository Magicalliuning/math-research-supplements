import EqualPacking

/-!
# An exact, unpriced, bounded multiplicity criterion for Wang's problem

The two inequalities on the total count make the search for a table
finite for a given input. The converse uses only the lower one.
-/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Grid

variable {d n m : ℕ} {A B : Finset (Site d)}

lemma aggregate_bound (x : Fin m → Fin n → Site d) (c : Fin m → ℕ)
    (hx : ∀ j i, x j i ∈ B)
    (hcap : ∀ b ∈ B, ∑ j, c j * copies (x j) b ≤ 2*m*n)
    (f : Site d → ℤ) (hf : ∀ b ∈ B, 0 ≤ f b) :
    (∑ j, (c j:ℤ) * ∑ i, f (x j i)) ≤ (2:ℤ)*m*n * ∑ b ∈ B, f b := by
  calc
    _ = ∑ j, (c j:ℤ) * ∑ b ∈ B, (copies (x j) b:ℤ) * f b := by
      exact Finset.sum_congr rfl fun j _ => by rw [count_price _ (hx j)]
    _ = ∑ b ∈ B, (∑ j, (c j:ℤ) * (copies (x j) b:ℤ)) * f b := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ b ∈ B, (2:ℤ)*m*n * f b := by
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap b hb) (hf b hb)
    _ = _ := (Finset.mul_sum _ _ _).symm

lemma select_word {a : ℕ} (hm : 0 < m)
    (x : Fin m → Fin n → Site d) (c : Fin m → ℕ) (hx : ∀ j i, x j i ∈ B)
    (hl : 2*m*a ≤ ∑ j, c j) (hcap : ∀ b ∈ B, ∑ j, c j * copies (x j) b ≤ 2*m*n)
    (f : Site d → ℤ) (hf : ∀ b ∈ B, 0 ≤ f b) :
    ∃ j, (a:ℤ) * ∑ i, f (x j i) ≤ n * ∑ b ∈ B, f b := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun j => ∑ i, f (x j i)) Finset.univ_nonempty
  let F := ∑ i, f (x j i)
  have hp : 0 ≤ F := Finset.sum_nonneg fun i _ => hf _ (hx j i)
  have hpos : 0 < (2:ℤ)*m := by positivity
  refine ⟨j,le_of_mul_le_mul_left ?_ hpos⟩
  have hl' : (2:ℤ)*m*a ≤ ∑ k, (c k:ℤ) := by exact_mod_cast hl
  calc
    _ = (2:ℤ)*m*a*F := (mul_assoc _ _ _).symm
    _ ≤ (∑ k, (c k:ℤ))*F := mul_le_mul_of_nonneg_right hl' hp
    _ = ∑ k, (c k:ℤ)*F := Finset.sum_mul _ _ _
    _ ≤ ∑ k, (c k:ℤ)*∑ i, f (x k i) := Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hj k hk) (Int.natCast_nonneg _)
    _ ≤ (2:ℤ)*m*n*∑ b ∈ B, f b := aggregate_bound x c hx hcap f hf
    _ = _ := mul_assoc _ _ _

theorem check_of_packing (h : EqualPacking d n) : Check d n := by
  intro A ha hr r hb f hf
  let B := nearLog A
  let m := B.card+1
  obtain ⟨s,x,c,hx,hl,_,hcap⟩ := h A ha hr
  have hm : 0 < m := Nat.succ_pos _
  have hs : B ⊆ near A := nearLog_subset_near _
  have hi (j) (i) : x j i ∈ B := (hx j).1 i
  have hsel (g : Site d → ℤ) (hg : ∀ a ∈ near A, 0 ≤ g a) :
      ∃ j, (A.card:ℤ) * ∑ i, g (x j i) ≤ n * ∑ a ∈ near A, g a := by
    obtain ⟨j,hj⟩ := select_word (a := A.card) hm x c hi hl hcap g
      (fun a ha => hg a (hs ha))
    exact ⟨j,hj.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun a h _ => hg a h)) (Int.natCast_nonneg _))⟩
  obtain ⟨j,hj⟩ := hsel f hf
  refine ⟨x j,fun i => hs (hi j i),fun l t ht => ?_,hj⟩
  let g : Site d → ℤ := fun a => r + t * a l
  have hg : ∀ a ∈ near A, 0 ≤ g a := by
    intro a ha'
    have he := abs_le.mp (hb a ha' l)
    unfold g
    rcases ht with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> omega
  obtain ⟨k,hk⟩ := hsel g hg
  have he (p) : (∑ i, g (x p i)) = (n:ℤ)*r + t*s l := by
    unfold g
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_apply,(hx p).2,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (A.card:ℤ) * ∑ i, g (x j i) ≤ _
  rw [he j,← he k]
  exact hk.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => le_add_of_nonneg_right zero_le_one) (Int.natCast_nonneg _))

theorem packing_iff (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    EqualPacking d n ↔ ∀ K : Set (V d), IsConvexBody K → CompletelyMixable n (uniformOn K) :=
  ⟨fun h => (check_iff d n hn).mp (check_of_packing h),
    fun h => packing_of_laws hd hn ((Pointwise.endpoint_iff d n).mpr h)⟩

theorem packing_reduction : WangProblem ↔ ∀ d ≥ 2, EqualPacking d (d+1) := by
  rw [integer_reduction]
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  rw [packing_iff d (d+1) (by omega) (by omega), check_iff d (d+1) (by omega)]

theorem packing_to_exact (h : EqualPacking d n) (hn : 2 ≤ n)
    {K : Set (V d)} (hk : IsConvexBody K) : Exact n K :=
  exact_of_check (check_of_packing h) hn hk

end Wang.Grid
