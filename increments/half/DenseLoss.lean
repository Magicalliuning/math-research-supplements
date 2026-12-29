import GridBounds
import MissingHalf
import PartCost

/-! For a tripartite core, the error from the tests, the adjustable
vertices and the outside connections is uniformly small. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dense
open SimpleGraph Finset Stars FairStates Tests Multi Tune
open scoped Classical
variable {n m k b j : ℕ}

lemma poly_bound (hm : 16 ≤ m) : 100*m*m*m ≤ 2^(2*m) := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [show 2*(m+1)=2*m+2 by omega,pow_add]
    have h0 : 2*(m+1) ≤ 3*m := by omega
    have hh := Nat.mul_le_mul (Nat.mul_le_mul h0 h0) h0
    nlinarith [show 0 ≤ m*m*m by omega]

lemma error_bound (hm : 16 ≤ m) (hb : 8*m ≤ b) (hb' : b ≤ 8*m*m)
    (hk : k+1 ≤ m) (hj : j ≤ m) :
    (((3*b*2*(k+1)+k+j : ℕ):ℝ)*step (8*m)) +
      ((3*b:ℕ):ℝ)*(3/4:ℝ)^(3*b-2*b) ≤ step m := by
  have hn : 3*b*2*(k+1)+k+j+3*b ≤ 100*m*m*m := by
    have h := Nat.mul_le_mul hb' hk
    have h1 : m*m ≤ m*m*m := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : m ≤ m*m := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have h₀ : ((3*b*2*(k+1)+k+j:ℕ):ℝ) + ((3*b:ℕ):ℝ) ≤ (2:ℝ)^(2*m) :=
    by exact_mod_cast hn.trans (poly_bound hm)
  have h1 := step_mono (show 3*m ≤ 8*m by omega)
  have h2 : (3/4:ℝ)^(3*b-2*b) ≤ step (3*m) := by
    have hsmall : (3/4:ℝ)^8 ≤ (1/2:ℝ)^3 := by norm_num
    apply le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 8*m ≤ 3*b-2*b by omega))
    unfold step
    rw [pow_mul,pow_mul (1/2:ℝ)]
    exact pow_le_pow_left₀ (by norm_num) hsmall _
  have h3 : (2:ℝ)^(2*m) * step (3*m) = step m := by
    unfold step
    rw [show 3*m=2*m+m by omega,one_div_pow,one_div_pow,pow_add]
    field_simp
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right h₀ (step_pos _).le).trans_eq h3

lemma near_product {ι : Type} (S : Finset ι) (d : ι → ℕ)
    (h : ∀ i ∈ S, m ≤ d i) :
    1-S.card*step m ≤ ∏ i ∈ S, keep (d i) ∧ (∏ i ∈ S, keep (d i)) ≤ 1 := by
  refine ⟨?_,prod_le_one (fun _ _ => keep_ge _) (fun _ _ => keep_le _)⟩
  have hl := lower_pow _ (step_pos m).le (step_le m) S.card
  rw [← prod_const] at hl
  exact hl.trans (prod_le_prod (fun _ _ => keep_ge m) (fun i hi => sub_le_sub_left (step_mono (h i hi)) _))

lemma large_probe (a : Fin b) (x : Fin (3*b)) (j : Bool) :
    b ≤ (probe (grid 3 b) (point a) x j).card := by
  let c := grid 3 b
  obtain ⟨i,hi⟩ := exists_ne (c x)
  have hs : univ.filter (fun v => c v=i) ⊆ probe c (point a) x j := by
    intro v hv
    have hh : v∈other c (c x) := (other_mem _ _).mpr (by rw [(mem_filter.mp hv).2];exact hi)
    cases j
    · exact mem_insert_of_mem hh
    exact mem_insert_of_mem (mem_insert_of_mem hh)
  exact (part_size (grid_wide 3 b) i).trans (card_le_card hs)

lemma batch_degree (a : Fin b) {V : Fans (3*b) j} (hv : ∀ i, m ≤ (V i).card)
    (hb : m ≤ b) (K : ℕ) : ∀ i, m ≤ (batch K (grid 3 b) (point a) V i).card := by
  intro i
  unfold batch atSlot
  cases (number _ _ _).symm i with
  | inl z => exact hb.trans (large_probe a _ _)
  | inr i => exact hv i

lemma stack_floor {A : Fans n k} {B : Fans n j} (ha : ∀ i, m ≤ (A i).card)
    (hb : ∀ i, m ≤ (B i).card) : ∀ i, m ≤ (stack A B i).card := by
  intro i
  unfold stack
  cases finSumFinEquiv.symm i with
  | inl i => exact ha i
  | inr i => exact hb i

#print axioms error_bound
#print axioms near_product
#print axioms large_probe
end OMA.S_half_connected_spanning_subgraphs.Dense
