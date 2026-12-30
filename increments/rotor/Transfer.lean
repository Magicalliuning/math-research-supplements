import RationalMode

/-!
The single origin criterion via the angular mode. Translation is bounded
even on arbitrary finite subsets with arbitrary labels. This proof is
independent of the earlier Fourier dipole transfer by @kamn.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual OMA.S_oeis_a402155

lemma div_tag (k r : ℕ) {a b : ℝ} (h : |a| ≤ b) : |tag k r*a| ≤ b := by
  have z := (abs_nonneg _).trans h
  unfold tag
  split
  · simpa using h
  · simpa using z

lemma angular_bound (m : ℤ) (r : ℕ) (p : Pt) : |angular m r p| ≤ 3 := by
  have e := angular_small (p.1-m) (p.2-1)
  have a := abs_le.mp (div_tag 1 r e.1)
  have b := abs_le.mp (div_tag 2 r e.2)
  have c := abs_le.mp (div_tag 3 r e.1)
  unfold angular
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [a,b,c]

lemma adjacent_far (m : ℤ) (r : ℕ) (p : Pt) (hp : 1 ≤ p.2) (hr : 4 ≤ rad m p) :
    |angular (m-1) r p - angular m r p| ≤ 2050/(rad m p:ℝ)^3 := by
  let x := p.1-m
  let y := p.2-1
  have hr' : (rad m p:ℝ) = max |(x:ℝ)| (y:ℝ) := rad_cast hp
  have hy : (0:ℝ) ≤ y := by exact_mod_cast (show 0 ≤ y by unfold y; omega)
  have hR : 4 ≤ max |(x:ℝ)| (y:ℝ) := by rw [← hr']; exact_mod_cast hr
  have z := RotorLog.dipole_shift hy hR
  have v : |vert ((x:ℝ)+1) y - vert x y| ≤ 700/(rad m p:ℝ)^3 := by rw [hr'];exact z.1
  have h : |horiz ((x:ℝ)+1) y - horiz x y| ≤ 650/(rad m p:ℝ)^3 := by rw [hr'];exact z.2
  have t1 := div_tag 1 r v
  have t2 := div_tag 2 r h
  have t3 := div_tag 3 r v
  have e : angular (m-1) r p - angular m r p =
      tag 1 r * (vert ((x:ℝ)+1) y - vert x y) +
      tag 2 r * (horiz ((x:ℝ)+1) y - horiz x y) -
      tag 3 r * (vert ((x:ℝ)+1) y - vert x y) := by
    simp only [angular,show p.1-(m-1) = x+1 by unfold x; omega,Int.cast_add,Int.cast_one]
    unfold x y
    ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  rw [← add_div,← add_div]
  norm_num

theorem adjacent_sum (m : ℤ) (d : Pt → ℕ) (S : Finset Pt) (hs : ∀ p ∈ S, 1 ≤ p.2) :
    ∑ p ∈ S, |angular (m-1) (d p) p - angular m (d p) p| ≤ 5293 := by
  let f (p : Pt) := angular (m-1) (d p) p - angular m (d p) p
  let A := S.filter (fun p => rad m p < 4)
  let B := S.filter (fun p => ¬rad m p < 4)
  have card : A.card ≤ 28 := by
    apply near_size (m := m)
    intro p hp
    exact ⟨hs _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have a : (∑ p ∈ A, |f p|) ≤ 168 := by
    calc
      _ ≤ ∑ _p ∈ A, (6:ℝ) := by
        refine sum_le_sum (fun p _ => ?_)
        exact (abs_sub _ _).trans ((add_le_add (angular_bound _ _ _) (angular_bound _ _ _)).trans
          (by norm_num))
      _ = (A.card:ℝ)*6 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by linarith only [show (A.card:ℝ) ≤ 28 by exact_mod_cast card]
  have b := shell_tail m f (C:=2050) (by norm_num) B 4 (by decide) (by
    intro p hp
    have h := hs _ (mem_filter.mp hp).1
    have u : 4 ≤ rad m p := le_of_not_gt (mem_filter.mp hp).2
    exact ⟨h,u,adjacent_far m _ _ h u⟩)
  have eq : (∑ p ∈ A, |f p|) + (∑ p ∈ B, |f p|) = ∑ p ∈ S, |f p| :=
    sum_filter_add_sum_filter_not _ _ _
  change ∑ p ∈ S, |f p| ≤ 5293
  norm_num at b
  linarith only [a,b,eq]

lemma adjacent_mode (n : ℕ) (m : ℤ) : |mode n (m-1) - mode n m| ≤ 5293 := by
  obtain ⟨R,h⟩ := large n
  have b := h R le_rfl
  let A := (faces R).filter (fun p => 1 ≤ p.2)
  have e (j : ℤ) : mode n j = ∑ p ∈ A, angular j (U n p) p := by
    rw [sum_mode b]
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp no
    have hy : ¬1 ≤ p.2 := fun a => no (mem_filter.mpr ⟨hp,a⟩)
    have z : U n p = 0 := if_neg hy
    rw [z]
    exact (empty_phase j p).1
  rw [e,e,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (adjacent_sum m _ A (fun _ hp => (mem_filter.mp hp).2))

lemma translate (m : ℤ) (n : ℕ) : |mode n m - mode n 0| ≤ 5293*|(m:ℝ)| := by
  induction m using Int.induction_on with
  | zero => simp
  | succ j ih =>
    have a := adjacent_mode n (j+1)
    rw [add_sub_cancel_right] at a
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_one] at ih ⊢
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)] at ih
    rw [abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1)]
    rw [abs_le] at a ih ⊢
    constructor <;> linarith
  | pred j ih =>
    have a := adjacent_mode n (-(j:ℤ))
    simp only [Int.cast_natCast,Int.cast_sub,Int.cast_one,Int.cast_neg,abs_neg] at ih ⊢
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)] at ih
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) j] : -(j:ℝ)-1 ≤ 0)]
    rw [abs_le] at a ih ⊢
    constructor <;> linarith

/-- Single arithmetic test for H4 on the true orbit, with one natural
bound on a rational sum and no harmonic measure on the right-hand side. -/
theorem origin_equivalence :
    (∀ m : ℤ, ∃ B : ℝ, ∀ n : ℕ, |(c n m:ℝ) - n*q m| ≤ B) ↔
    ∃ D : ℕ, ∀ n : ℕ, |rationalMode n 0| ≤ D := by
  rw [← test_iff,at_site,all_targets]
  constructor
  · exact fun h => h 0
  · rintro ⟨B,h⟩ m
    refine ⟨B+5293*|(m:ℝ)|,fun n => ?_⟩
    have x := abs_le.mp (h n)
    have y := abs_le.mp (translate m n)
    rw [abs_le]
    constructor <;> linarith

end RotorMode
end
#print axioms RotorMode.adjacent_sum
#print axioms RotorMode.translate
#print axioms RotorMode.origin_equivalence
