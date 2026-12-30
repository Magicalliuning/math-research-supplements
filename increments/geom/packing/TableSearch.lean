import PackingCriterion

/-!
# A finite boolean test with an explicit counterexample map

The test is intentionally exhaustive. Its equivalence and the
implication from a negative answer use no external computation.
-/
open MeasureTheory Set SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Grid

variable {d n a : ℕ} {A B : Finset (Site d)}

def admissible (B : Finset (Site d)) (n a : ℕ) : Bool :=
  let m := B.card + 1
  let U := (2*a+1)*m
  decide (∃ (x : Fin m → Fin n → B) (c : Fin m → Fin (U+1)),
    (∀ j, (∑ i, (x j i : Site d)) = ∑ i, (x (0 : Fin (B.card + 1)) i : Site d)) ∧
    2*m*a ≤ ∑ j, (c j).val ∧ (∑ j, (c j).val) ≤ U ∧
    ∀ b ∈ B, ∑ j, (c j).val * (∑ i, if (x j i : Site d) = b then 1 else 0) ≤ 2*m*n)

theorem admissible_iff : admissible B n a = true ↔ Table a B n := by
  unfold admissible Table
  dsimp only
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨x,c,he,hl,hu,hc⟩
    exact ⟨∑ i, (x 0 i : Site d),fun j i => (x j i).val,fun j => (c j).val,
      fun j => ⟨fun i => (x j i).property,he j⟩,hl,hu,hc⟩
  rintro ⟨s,x,c,hx,hl,hu,hc⟩
  have hb (j) : c j < (2*a+1)*(B.card+1)+1 := Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hu)
  refine ⟨fun j i => ⟨x j i,(hx j).1 i⟩,fun j => ⟨c j,hb j⟩,fun j => ?_,hl,hu,hc⟩
  exact (hx j).2.trans (hx 0).2.symm

private def intBlock (x : ℤ) (r : ℕ) : Finset ℤ :=
  (Finset.range (2*r+1)).image fun j : ℕ => x - (r:ℤ) + (j:ℤ)

private lemma intBlock_eq (x : ℤ) (r : ℕ) :
    intBlock x r = Finset.Icc (x - (r:ℤ)) (x + r) := by
  ext y
  simp only [intBlock,Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨(y-x+r).toNat,by omega,by omega⟩

def passed (A : Finset (Site d)) (n : ℕ) : Bool :=
  let r := Nat.clog 2 (d+1) + 1
  let B := A.biUnion fun x => Fintype.piFinset fun i => intBlock (x i) r
  admissible B n A.card

lemma passed_iff : passed A n = true ↔ Table A.card (nearLog A) n := by
  unfold passed
  dsimp only
  rw [admissible_iff]
  simp only [intBlock_eq,Nat.cast_add,Nat.cast_one,nearLog]

noncomputable def witness (A : Finset (Site d)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm '' pad A

theorem witness_body (ha : A.Nonempty) : IsConvexBody (witness A) :=
  (pad_body ha).image _

theorem failure_witness (hd : 0 < d) (hn : 2 ≤ n)
    (ha : A.Nonempty) (hr : Rounded A) (hfail : passed A n = false) :
    IsConvexBody (witness A) ∧ ¬ CompletelyMixable n (uniformOn (witness A)) := by
  have hk := witness_body ha
  refine ⟨hk,fun h => ?_⟩
  let e : V d ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hh := Pointwise.exact_to_pointwise hk e ((exact_iff _ hk _).mpr h)
  have he : e '' witness A = pad A := by
    change e '' (e.symm '' pad A) = pad A
    simp only [image_image,e.apply_symm_apply,image_id']
  rw [he] at hh
  have ht := table_of_allocation (pad_volume hd ha) (allocate_pad hh hn ha hr)
  exact Bool.false_ne_true (hfail.symm.trans (passed_iff.mpr ht))

theorem counterexample_iff :
    ¬ WangProblem ↔ ∃ (d : ℕ) (A : Finset (Site d)), 2 ≤ d ∧
      A.Nonempty ∧ Rounded A ∧ passed A (d+1) = false := by
  rw [packing_reduction]
  constructor
  · intro h
    by_contra! he
    exact h fun d hd A ha hr => passed_iff.mp (by
      cases hh : passed A (d+1) with
      | false => exact False.elim (by simpa [hh] using he d A hd ha hr)
      | true => rfl)
  rintro ⟨d,A,hd,ha,hr,hf⟩ h
  exact Bool.false_ne_true (hf.symm.trans (passed_iff.mpr (h d hd A ha hr)))

end Wang.Grid
