import Angular

/-!
A uniform, summable remainder for the leading angular mode of the true
all-south walk. The sum in the criterion uses the actual final rotor phases.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155

/-- This comparison is independent of reachability and of the size of S.
Only applying it to the terminal departure field will identify the count. -/
theorem tail (m : ℤ) (d : Pt → ℕ) (S : Finset Pt) {k : ℕ} (hk : 4 ≤ k)
    (support : ∀ p ∈ S, 1 ≤ p.2 ∧ k ≤ rad m p) :
    ∑ p ∈ S, |remAt m (d p) p| ≤ 50000000/(k:ℝ) := by
  rw [show (50000000:ℝ) = 10 * 5000000 by norm_num]
  refine shell_tail m (fun p => remAt m (d p) p) (by norm_num) S k (by omega) ?_
  intro p hp
  obtain ⟨a,b⟩ := support p hp
  exact ⟨a,b,far m _ _ a (hk.trans b)⟩

theorem summable_error (m : ℤ) (d : Pt → ℕ) (S : Finset Pt) (hs : ∀ p ∈ S, 1 ≤ p.2) :
    ∑ p ∈ S, |remAt m (d p) p| ≤ 12500420 := by
  let A := S.filter (fun p => rad m p < 4)
  let B := S.filter (fun p => ¬rad m p < 4)
  have card : A.card ≤ 28 := by
    apply near_size (m := m)
    intro p hp
    exact ⟨hs _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have a : (∑ p ∈ A, |remAt m (d p) p|) ≤ 420 := by
    calc
      _ ≤ ∑ _p ∈ A, (15:ℝ) := sum_le_sum (fun p _ => small _ _ p)
      _ = (A.card:ℝ)*15 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by linarith only [show (A.card:ℝ) ≤ 28 by exact_mod_cast card]
  have b := tail m d B (le_refl 4) (fun p hp => ⟨hs _ (mem_filter.mp hp).1,
    le_of_not_gt (mem_filter.mp hp).2⟩)
  have eq : (∑ p ∈ A, |remAt m (d p) p|) + (∑ p ∈ B, |remAt m (d p) p|) =
      ∑ p ∈ S, |remAt m (d p) p| := sum_filter_add_sum_filter_not _ _ _
  norm_num at b
  linarith only [a,b,eq]

def mode (n : ℕ) (m : ℤ) : ℝ := ∑ᶠ p : Pt, angular m (U n p) p

lemma empty_phase (m : ℤ) (p : Pt) :
    angular m 0 p = 0 ∧ part m 0 p = 0 ∧ remAt m 0 p = 0 := by
  norm_num [remAt,angular,part,tag]

theorem sum_mode {R : ℤ} {n : ℕ} (b : Fits R n) (m : ℤ) :
    mode n m = ∑ p ∈ faces R, angular m (U n p) p := by
  apply finsum_eq_sum_of_support_subset
  intro p hp
  have a : U n p ≠ 0 := by
    intro e
    apply hp
    change angular m (U n p) p = 0
    rw [e]; exact (empty_phase m p).1
  have := b.2 p a
  change p ∈ faces R
  simp only [faces,mem_product,mem_Icc]
  omega

theorem uniform (n : ℕ) (m : ℤ) :
    |(c n m:ℝ) - n*q m + mode n m| ≤ 12500421 := by
  obtain ⟨R,h⟩ := large n
  have b := h R le_rfl
  let A := (faces R).filter (fun p => 1 ≤ p.2)
  have eq : ∑ p ∈ A, |remAt m (U n p) p| =
      ∑ p ∈ faces R, |remAt m (U n p) p| := by
    apply sum_subset (filter_subset _ _)
    intro p hp notA
    have ne : ¬1 ≤ p.2 := fun a => notA (mem_filter.mpr ⟨hp,a⟩)
    have zero : U n p = 0 := if_neg ne
    rw [zero,(empty_phase m p).2.2,abs_zero]
  have a := summable_error m (U n) A (fun _ hp => (mem_filter.mp hp).2)
  rw [eq] at a
  have upper := (abs_sum_le_sum_abs (fun p => remAt m (U n p) p) (faces R)).trans a
  have e : (c n m:ℝ) - n*q m + mode n m =
      tag 1 (U n (m,1)) - ∑ p ∈ faces R, remAt m (U n p) p := by
    rw [discrepancy b m,sum_mode b m]
    simp only [remAt,sum_sub_distrib]
    ring
  rw [e]
  have z : |tag 1 (U n (m,1))| ≤ 1 := by unfold tag;split <;> norm_num
  exact (abs_sub _ _).trans ((add_le_add z upper).trans (by norm_num))

theorem at_site (m : ℤ) :
    (∃ B : ℝ, ∀ n : ℕ, |(c n m:ℝ) - n*q m| ≤ B) ↔
    (∃ B : ℝ, ∀ n : ℕ, |mode n m| ≤ B) := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨B+12500421,fun n => ?_⟩
    have x := abs_le.mp (h n)
    have y := abs_le.mp (uniform n m)
    rw [abs_le];constructor <;> linarith
  · rintro ⟨B,h⟩
    refine ⟨B+12500421,fun n => ?_⟩
    have x := abs_le.mp (h n)
    have y := abs_le.mp (uniform n m)
    rw [abs_le];constructor <;> linarith

theorem all_targets :
    (∀ m : ℤ, ∃ B : ℝ, ∀ n : ℕ, |(c n m:ℝ) - n*q m| ≤ B) ↔
    (∀ m : ℤ, ∃ B : ℝ, ∀ n : ℕ, |mode n m| ≤ B) :=
  forall_congr' at_site

end RotorMode
end
#print axioms RotorMode.tail
#print axioms RotorMode.uniform
#print axioms RotorMode.all_targets
