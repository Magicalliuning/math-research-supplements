import Carry
noncomputable section
namespace RotorCycles
open Finset OMA.S_oeis_a402155

def leftErr (z w t : ZTable) (e : Bool) (v : ℤ × ℤ) :=
  side e (ZA z v.1 v.2 + ZA w v.1 v.2) (ZA t v.1 v.2) - side e (z v + w v) (t v)

lemma incoming_sum (z w t : ZTable) (e : Bool) (S : Finset (ℤ × ℤ))
    (hh : ∀ v, z v % 4 ≠ 0 → w v % 4 ≠ 0 → v ∈ S)
    (D : Finset (ℤ × ℤ)) (hD : ∀ v, (z+w) v ≠ t v → v ∈ D) :
    ∑ v ∈ D, leftErr z w t e v ≤ ∑ v ∈ S, overlap z w v := by
  unfold leftErr
  rw [sum_sub_distrib,sub_le_iff_le_add]
  have a := carry_bound z w e S hh D
  have b : (∑ v ∈ D, side e (ZA (z+w) v.1 v.2) (ZA t v.1 v.2)) ≤
      ∑ v ∈ D, side e (z v + w v) (t v) := by
    cases e
    · exact cut_sum t (z+w) D (fun v h => hD v (Ne.symm h))
    · exact cut_sum (z+w) t D hD
  refine le_trans ?_ (add_le_add a b)
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => side_sub e _ _ _

lemma prefix_out {n : ℕ} {z : ZTable} (hz : Balanced n z) (m : ℤ) :
    ZA z m 0 = (c n m:ℤ) := (floor_ZA hz.2.1 m).trans (boundary_count hz m)

def payment (D : Finset ℤ) (n : ℕ) : ℤ := ∑ x ∈ D, (c n x:ℤ)

theorem bound_side {n m : ℕ} {z w : ZTable} (hz : Balanced n z) (hw : Balanced m w)
    (S : Finset (ℤ × ℤ)) (hh : ∀ v, z v % 4 ≠ 0 → w v % 4 ≠ 0 → v ∈ S)
    (e : Bool) (A : Finset ℤ) :
    (∑ x ∈ A, side e ((c n x:ℤ) + (c m x:ℤ)) (c (n+m) x)) ≤
    ∑ v ∈ S, overlap z w v := by
  let t := realTable (n+m)
  have ht : Balanced (n+m) t := actual _
  obtain ⟨X,hX⟩ := hz.1
  obtain ⟨Y,hY⟩ := hw.1
  obtain ⟨Z,hZ⟩ := ht.1
  let f := fun x : ℤ => (x,(0:ℤ))
  let D := A.image f ∪ (X ∪ Y ∪ Z)
  have hD (v : ℤ × ℤ) (ne : (z+w) v ≠ t v) : v ∈ D := by
    apply mem_union.mpr
    right
    by_contra no
    simp only [mem_union,not_or] at no
    have ez : z v=0 := by by_contra h;exact no.1.1 (hX v h)
    have ew : w v=0 := by by_contra h;exact no.1.2 (hY v h)
    have et : t v=0 := by by_contra h;exact no.2 (hZ v h)
    exact ne (by simp [ez,ew,et])
  have nonneg (v : ℤ × ℤ) : 0 ≤ leftErr z w t e v := by
    rcases v with ⟨x,y⟩
    by_cases hy : 1 ≤ y
    · unfold leftErr
      rw [hz.2.2 _ _ hy, hw.2.2 _ _ hy,ht.2.2 _ _ hy]
      have g : injection (n+m) x y = injection n x y + injection m x y := by
        unfold injection
        split <;> simp
      rw [g]
      cases e <;> simp only [side,pos,if_true,if_false,Bool.false_eq_true] <;> omega
    · have h : y ≤ 0 := by omega
      unfold leftErr
      rw [hz.2.1 _ h,hw.2.1 _ h,ht.2.1 _ h,add_zero,
          show side e 0 0 = 0 by simp [side,pos],sub_zero]
      exact side_nonneg _ _ _
  refine le_trans ?_ (incoming_sum z w t e S hh D hD)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show A.image f ⊆ D from subset_union_left) (fun v _ _ => nonneg v))
  have inj : Set.InjOn f (A:Set ℤ) := fun _ _ _ _ g => congrArg Prod.fst g
  rw [sum_image inj]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  unfold f leftErr
  simp only [prefix_out hz,prefix_out hw,prefix_out ht,hz.2.1 (x,0) le_rfl,
    hw.2.1 (x,0) le_rfl,ht.2.1 (x,0) le_rfl,add_zero,
    show side e 0 0 = 0 by simp [side,pos],sub_zero]

theorem superpose {n m : ℕ} {z w : ZTable} (hz : Balanced n z) (hw : Balanced m w)
    (S : Finset (ℤ × ℤ)) (hh : ∀ v, z v % 4 ≠ 0 → w v % 4 ≠ 0 → v ∈ S)
    (A : Finset ℤ) :
    |payment A (n+m) - payment A n - payment A m| ≤
    ∑ v ∈ S, overlap z w v := by
  rw [abs_le]
  constructor
  · rw [neg_le]
    refine le_trans ?_ (bound_side hz hw S hh true A)
    unfold payment
    rw [show ∀ a b c : ℤ, -(a-b-c) = b+c-a by intros; ring,← sum_add_distrib,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_left _ _
  · refine le_trans ?_ (bound_side hz hw S hh false A)
    unfold payment
    rw [sub_sub,← sum_add_distrib,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_left _ _

def score (n : ℕ) : ℤ := 2*((c n 0:ℤ)+c n 1)-n

theorem score_overlap {n m : ℕ} {z w : ZTable} (hz : Balanced n z) (hw : Balanced m w)
    (S : Finset (ℤ × ℤ)) (hh : ∀ v, z v % 4 ≠ 0 → w v % 4 ≠ 0 → v ∈ S) :
    |score (n+m) - score n - score m| ≤ 2 * ∑ v ∈ S, overlap z w v := by
  have h := superpose hz hw S hh {0,1}
  simp only [payment,sum_pair (by decide : (0:ℤ)≠1)] at h
  unfold score
  rw [abs_le] at *
  push_cast
  constructor <;> linarith

end RotorCycles
end
#print axioms RotorCycles.superpose
#print axioms RotorCycles.score_overlap
