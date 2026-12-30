import NegativeIndex
/-! The last five ordered entries can all be increased arbitrarily
without losing absolute separability if the first four are held fixed.
No APPT premise on the enlarged spectrum is needed. -/
noncomputable section
open Matrix
namespace Qutrit.FiveTail
open Wick

def Raises (x y : Spec) : Prop :=
  (∀ i : Fin 9, i < 4 → x i = y i) ∧ (∀ i : Fin 9, 4 ≤ i → x i ≤ y i)

theorem raised {x y : Spec} (h : Raises x y) (hy : Antitone y) (hn : ∀ i, 0 ≤ y i)
    (hx : ASep x) : ASep y := by
  intro U hu
  by_cases hz : y = 0
  · simpa [hz,orbit] using Sep.zero
  have ht : 0 < total y := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun i _ => hn i) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hn i) (Ne.symm hi)⟩
  apply TailSix.dual_matrix (orbit_herm ..) (by rw [trace_orbit hu]; exact ht)
  intro V w hv ho _ hb
  have hp := (hx V hv).evaluate ((block_iff ..).mp hb)
  rw [spectral_equal hv] at hp
  apply le_trans hp
  apply le_trans _ (spectral_lower hv hu hy ho)
  apply Finset.sum_le_sum
  intro i _
  rcases lt_or_ge i 4 with hi|hi
  · exact le_of_eq (by rw [h.1 i hi])
  exact mul_le_mul_of_nonneg_right (h.2 i hi) ((Segre.fifth hv ho hb).trans (ho hi))

def flat (x : Spec) : Spec := fun i => if i < 4 then x i else x 8

def Completion (x y : Spec) : Prop :=
  Antitone y ∧ (∀ i : Fin 9, i < 4 → y i = x i) ∧ y 8 = x 8

theorem flat_completion {x : Spec} (ho : Antitone x) : Completion x (flat x) := by
  refine ⟨?_,fun i hi => if_pos hi,if_neg (by decide)⟩
  intro i j hij
  unfold flat
  split_ifs with h h'
  · exact ho hij
  · exact False.elim (by omega)
  · exact ho (Fin.le_last _)
  · exact le_rfl

theorem completion_iff {x : Spec} (ho : Antitone x) (hp : 0 ≤ x 8) :
    (∀ y, Completion x y → ASep y) ↔ ASep (flat x) := by
  refine ⟨fun h => h _ (flat_completion ho),fun h y hy => ?_⟩
  apply raised _ hy.1 (fun i => (hp.trans_eq hy.2.2.symm).trans (hy.1 (Fin.le_last i))) h
  exact ⟨fun i hi => (if_pos hi).trans (hy.2.1 i hi).symm,
    fun i hi => (if_neg hi.not_gt).trans_le (hy.2.2.symm.trans_le (hy.1 (Fin.le_last i)))⟩

theorem completion_with_ppt {x : Spec} (ho : Antitone x) (hp : 0 ≤ x 8) :
    (∀ y, Completion x y → Feasible y ∧ ASep y) ↔ ASep (flat x) := by
  refine ⟨fun h => (h _ (flat_completion ho)).2,fun h y hy => ?_⟩
  have hs := (completion_iff ho hp).mpr h y hy
  have hn (i : Fin 9) : 0 ≤ y i := (hp.trans_eq hy.2.2.symm).trans (hy.1 (Fin.le_last i))
  exact ⟨(hildebrand_iff hy.1 hn).mp (fun V hv => (hs V hv).ppt),hs⟩

theorem flat_bad {x : Spec} {V : Frame} {w : Spec} (hx : Antitone x)
    (hv : Unitary V) (ho : Monotone w) (hb : Block V w) (hneg : price x w < 0) :
    ¬ Sep (orbit V (flat x)) := by
  apply returns_bad hv hb
  apply lt_of_le_of_lt _ hneg
  apply Finset.sum_le_sum
  intro i _
  unfold flat
  split
  · exact le_rfl
  next hi =>
    exact mul_le_mul_of_nonneg_right (hx (Fin.le_last i))
      ((Segre.fifth hv ho hb).trans (ho (not_lt.mp hi)))

theorem reduction :
    DensityQuestion ↔ OnFace (fun x => x 4 = x 8) ∧
      (∀ x, Feasible x → Residual x → ¬ Feasible (flat x) → ASep x) := by
  rw [density_equivalence,physical_iff]
  constructor
  · intro h
    exact ⟨fun x hx _ => homogeneous.mp h x hx,fun x hx _ _ => homogeneous.mp h x hx⟩
  · rintro ⟨h1,h2⟩
    apply residual_iff.mpr
    intro x hx hr
    by_cases hf : Feasible (flat x)
    · have hs := h1 _ hf (by norm_num [flat])
      exact (completion_iff hx.1 (hx.2.1 8)).mpr hs x ⟨hx.1,fun _ _ => rfl,rfl⟩
    exact h2 x hx hr hf

#check completion_with_ppt
#print axioms raised
#print axioms completion_iff
#print axioms completion_with_ppt
#print axioms reduction
end Qutrit.FiveTail
