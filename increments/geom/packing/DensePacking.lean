import TableSearch
import PureLattice

/-!
# Only sets with a prescribed small relative boundary need be checked

The threshold Q is fixed in advance. There is no requirement to solve
the packing problem for inputs that fail its density hypothesis.
-/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Grid

variable {d n : ℕ} {A B : Finset (Site d)}

def DensePacking (d n Q : ℕ) :=
  ∀ A : Finset (Site d), A.Nonempty → Rounded A →
    Q * (nearLog A).card ≤ (Q+1)*A.card →
    (∀ a ∈ nearLog A, ∀ j, 0 ≤ a j) → Table A.card (nearLog A) n

lemma table_prices (h : Table A.card B n) {r : ℤ} (hb : ∀ b ∈ B, ∀ j, |b j| ≤ r)
    (f : Site d → ℤ) (hf : ∀ b ∈ B, 0 ≤ f b) :
    ∃ y : Fin n → Site d, (∀ i, y i ∈ B) ∧
      (∀ (l : Fin d) (t : ℤ), t = 1 ∨ t = -1 →
        (A.card:ℤ) * ∑ i, (r + t * y i l) ≤ n * ∑ b ∈ B, (r + t * b l + 1)) ∧
      (A.card:ℤ) * ∑ i, f (y i) ≤ n * ∑ b ∈ B, f b := by
  obtain ⟨s,x,c,hx,hl,_,hcap⟩ := h
  have hi (j) (i) : x j i ∈ B := (hx j).1 i
  have hm : 0 < B.card+1 := Nat.succ_pos _
  obtain ⟨j,hj⟩ := select_word (a := A.card) hm x c hi hl hcap f hf
  refine ⟨x j,hi j,fun l t ht => ?_,hj⟩
  let g : Site d → ℤ := fun b => r + t*b l
  have hg : ∀ b ∈ B, 0 ≤ g b := by
    intro b h
    have he := abs_le.mp (hb b h l)
    unfold g
    rcases ht with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> omega
  obtain ⟨k,hk⟩ := select_word (a := A.card) hm x c hi hl hcap g hg
  have he (p) : (∑ i, g (x p i)) = (n:ℤ)*r + t*s l := by
    unfold g
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_apply,(hx p).2,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (A.card:ℤ) * ∑ i, g (x j i) ≤ _
  rw [he j,← he k]
  exact hk.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right zero_le_one) (Int.natCast_nonneg _))

theorem pure_of_dense {Q : ℕ} (h : DensePacking d n Q) : PureLatticeCheck d n := by
  intro q _
  refine ⟨Q+q,by omega,fun A ha hr hd r hb cuts => ?_⟩
  have hc := Finset.card_le_card (subset_nearLog A)
  have hd' : Q*(nearLog A).card ≤ (Q+1)*A.card := by
    have ht := Nat.mul_le_mul_left q hc
    rw [add_mul,Nat.add_right_comm Q q 1,add_mul] at hd
    omega
  have ht := h A ha hr hd' (fun _ h j => (hb _ h j).1)
  have hb' (a) (ha : a ∈ nearLog A) (j) : |a j| ≤ r := by
    rw [abs_of_nonneg (hb a ha j).1]; exact (hb a ha j).2
  let f : Site d → ℤ := fun a => energyPrice r a +
      (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum
  refine table_prices (A := A) ht hb' f ?_
  intro a ha
  refine add_nonneg (energyPrice_nonneg (hb' _ ha)) (List.sum_nonneg ?_)
  intro u hu
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
  exact abs_nonneg _

theorem dense_iff (d n Q : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    DensePacking d n Q ↔ EqualPacking d n :=
  ⟨fun h => (packing_iff d n hd hn).mpr ((pureLattice_iff d n hn).mp (pure_of_dense h)),
    fun h A ha hr _ _ => h A ha hr⟩

theorem dense_reduction (Q : ℕ → ℕ) :
    WangProblem ↔ ∀ d ≥ 2, DensePacking d (d+1) (Q d) := by
  rw [packing_reduction]
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  rw [dense_iff d (d+1) (Q d) (by omega) (by omega)]

end Wang.Grid
