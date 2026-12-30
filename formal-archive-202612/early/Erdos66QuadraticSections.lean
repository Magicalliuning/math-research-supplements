import Mathlib

/-! A dimension bound for finite systems in which every coordinate square
is an affine linear combination of the coordinates. -/

namespace Erdos66QuadraticSections

open Finset Submodule

variable {F ι Z : Type*} [Field F] [Fintype ι] [Fintype Z]

/-- At most `2^r` points can be separated by `r` coordinates whose
squares on the points are affine linear functions of those coordinates. -/
theorem quadratic_section_card (x : ι → Z → F) (c : ι → F) (L : ι → ι → F)
    (square : ∀ i, x i * x i = c i • (1 : Z → F) + ∑ j, L i j • x j)
    (sep : ∀ a b : Z, a ≠ b → ∃ i, x i a ≠ x i b) :
    Fintype.card Z ≤ 2 ^ Fintype.card ι := by
  classical
  let mon (S : Finset ι) : Z → F := ∏ i ∈ S, x i
  let W := span F (Set.range mon)
  have gen (S) : mon S ∈ W := subset_span ⟨S,rfl⟩
  have one : (1 : Z → F) ∈ W := by simpa [mon] using gen ∅
  have step (S : Finset ι) : ∀ i, x i * mon S ∈ W := by
    induction S using Finset.strongInductionOn
    rename_i S ih
    all_goals
      intro i
      by_cases hi : i ∈ S
      · let T := S.erase i
        have sub : T ⊂ S := erase_ssubset hi
        have prod : mon S = x i * mon T := by
          dsimp [mon,T]
          exact (mul_prod_erase S x hi).symm
        rw [prod, ← mul_assoc, square, add_mul, sum_mul, smul_mul_assoc, one_mul]
        apply W.add_mem (W.smul_mem _ (gen T))
        apply W.sum_mem
        intro j _
        rw [smul_mul_assoc]
        exact W.smul_mem _ (ih T sub j)
      · have h : mon (insert i S) = x i * mon S := prod_insert hi
        exact h ▸ gen (insert i S)
  have coord (i) (v : Z → F) (hv : v ∈ W) : x i * v ∈ W := by
    induction hv using span_induction with
    | mem v h => obtain ⟨S,rfl⟩ := h; exact step S i
    | zero => simp
    | add a b _ _ ha hb => simpa [mul_add] using W.add_mem ha hb
    | smul t v _ h => simpa [mul_smul_comm] using W.smul_mem t h
  have isolate (a : Z) (S : Finset Z) (ha : a ∉ S) :
      ∃ f ∈ W, f a = 1 ∧ ∀ z ∈ S, f z = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one, rfl, by simp⟩
    | @insert b S hb ih =>
      have ab : a ≠ b := fun e => ha (e ▸ mem_insert_self b S)
      obtain ⟨i,hi⟩ := sep a b ab
      obtain ⟨v,hv,va,vz⟩ := ih (fun e => ha (mem_insert_of_mem e))
      let f := (x i a-x i b)⁻¹ • (x i * v - x i b • v)
      refine ⟨f,W.smul_mem _ (W.sub_mem (coord i v hv) (W.smul_mem _ hv)), ?_, ?_⟩
      · simp [f,Pi.smul_apply,smul_eq_mul,va,sub_ne_zero.mpr hi]
      · intro z hz
        rcases mem_insert.mp hz with rfl | h
        · simp [f,Pi.smul_apply,smul_eq_mul]
        · simp [f,Pi.smul_apply,smul_eq_mul,vz z h]
  have delta (a : Z) : ∃ f ∈ W, f a = 1 ∧ ∀ b, b ≠ a → f b = 0 := by
    obtain ⟨f,hf,fa,h⟩ := isolate a (univ.erase a) (notMem_erase _ _)
    exact ⟨f,hf,fa,fun b hb => h b (mem_erase.mpr ⟨hb,mem_univ b⟩)⟩
  choose d hd diag off using delta
  have top : W = ⊤ := eq_top_iff.mpr (by
    intro v _
    have repr : ∑ a, v a • d a = v := by
      funext b
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [sum_eq_single b]
      · simp [diag]
      · intro a _ hab
        rw [off a b hab.symm,mul_zero]
      · simp
    exact repr ▸ W.sum_mem (fun a _ => W.smul_mem _ (hd a)))
  have dim := finrank_range_le_card (R := F) mon
  change Module.finrank F W ≤ Fintype.card (Finset ι) at dim
  rw [top,finrank_top] at dim
  simpa [Module.finrank_fintype_fun_eq_card] using dim

/-- An arbitrary affine target for a quadratic parametrisation has at
most `2^r` preimages if the coefficient matrix of the squared parameters
has a left inverse. The output dimension may exceed the parameter count. -/
theorem transverse_fibre {J : Type*} [Fintype J] [DecidableEq ι]
    (A B : Matrix J ι F) (U : Matrix ι J F) (left : U*A = 1)
    (b : J → F) (S : Finset (ι → F))
    (hits : ∀ v ∈ S, A.mulVec (fun j => (v j)^2) + B.mulVec v = b) :
    S.card ≤ 2^Fintype.card ι := by
  classical
  let x (i : ι) (v : S) := v.val i
  have sep (v w : S) (ne : v ≠ w) : ∃ i, x i v ≠ x i w := by
    by_contra! h
    exact ne (Subtype.ext (funext h))
  have square (i : ι) :
      x i * x i = (U.mulVec b) i • (1 : S → F) + ∑ j, (-(U*B) i j) • x j := by
    funext v
    have h := congrArg (fun c => U.mulVec c) (hits v.val v.property)
    simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,left,Matrix.one_mulVec] at h
    have e := congrFun h i
    change (v.val i)^2 + ((U*B).mulVec v.val) i = U.mulVec b i at e
    simp only [x,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
      mul_one,Finset.sum_apply,neg_mul,Finset.sum_neg_distrib]
    change v.val i * v.val i = U.mulVec b i + -((U*B).mulVec v.val i)
    linear_combination e
  simpa using quadratic_section_card x _ _ square sep

/-- After discarding the covering labels, each remaining off-diagonal
labelled row injects into the actual sum row of the two trimmed unions.
Only labels and endpoints which occur at this target need to be unique. -/
theorem surviving_label_pairs {I G : Type*} [DecidableEq I] [DecidableEq G]
    [AddCommGroup G] (pairs : Finset (I × I)) (full kept : I → Finset G)
    (first second : Finset I) (n : G)
    (allowed : ∀ ab ∈ pairs, ab.1 ∈ first ∧ ab.2 ∈ second)
    (retain : ∀ ab ∈ pairs, ∀ x ∈ full ab.1, n-x ∈ full ab.2 →
      x ∈ kept ab.1 ∧ n-x ∈ kept ab.2)
    (unique : ∀ ab ∈ pairs, ∀ cd ∈ pairs, ∀ x ∈ full ab.1, n-x ∈ full ab.2 →
      x ∈ full cd.1 → n-x ∈ full cd.2 → ab = cd) :
    (∑ ab ∈ pairs, ((full ab.1).filter fun x => n-x ∈ full ab.2).card) ≤
      ((first.biUnion kept).filter fun x => n-x ∈ second.biUnion kept).card := by
  classical
  let row (ab : I × I) := (full ab.1).filter fun x => n-x ∈ full ab.2
  have disj : (↑pairs : Set (I × I)).PairwiseDisjoint row := by
    intro ab hab cd hcd ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    exact ne (unique ab hab cd hcd x hx1 hx2 hy1 hy2)
  have inc : pairs.biUnion row ⊆
      (first.biUnion kept).filter fun x => n-x ∈ second.biUnion kept := by
    intro x hx
    obtain ⟨ab,hab,hit⟩ := mem_biUnion.mp hx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hit
    obtain ⟨hk1,hk2⟩ := retain ab hab x hx1 hx2
    obtain ⟨h1,h2⟩ := allowed ab hab
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,h1,hk1⟩,mem_biUnion.mpr ⟨_,h2,hk2⟩⟩
  calc
    _ = (pairs.biUnion row).card := (card_biUnion disj).symm
    _ ≤ _ := card_le_card inc

/-- The vertex union of a maximal matching covers all nonempty witness
sets, and costs at most three labels per chosen witness. -/
theorem three_label_cover {I : Type*} [DecidableEq I] (family : Finset (Finset I))
    (short : ∀ e ∈ family, e.card ≤ 3) (nonempty : ∀ e ∈ family, e.Nonempty)
    (budget : ℕ) (cap : ∀ M : Finset (Finset I), M ⊆ family →
      (↑M : Set (Finset I)).PairwiseDisjoint id → M.card ≤ budget) :
    ∃ C : Finset I, C.card ≤ 3*budget ∧ ∀ e ∈ family, ∃ i ∈ e, i ∈ C := by
  classical
  let candidates := family.powerset.filter fun M : Finset (Finset I) =>
    (↑M : Set (Finset I)).PairwiseDisjoint id
  have base : (∅ : Finset (Finset I)) ∈ candidates := by simp [candidates]
  obtain ⟨M,hM,maximal⟩ := exists_max_image candidates Finset.card ⟨∅,base⟩
  obtain ⟨sub,disj⟩ := mem_filter.mp hM
  have contain : M ⊆ family := mem_powerset.mp sub
  refine ⟨M.biUnion id, ?_, ?_⟩
  · calc
      _ ≤ ∑ e ∈ M, e.card := card_biUnion_le
      _ ≤ ∑ _e ∈ M, 3 := sum_le_sum fun e he => short e (contain he)
      _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 (cap M contain disj)
  · intro e he
    by_contra! miss
    have notin : e ∉ M := by
      intro h
      obtain ⟨i,hi⟩ := nonempty e he
      exact miss i hi (mem_biUnion.mpr ⟨e,h,hi⟩)
    have enlarged : insert e M ∈ candidates := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset he contain),?_⟩
      intro a ha b hb ne
      by_cases ae : a = e
      · subst a
        have inB : b ∈ M := (mem_insert.mp hb).resolve_left ne.symm
        exact Finset.disjoint_left.mpr fun i hi hj => miss i hi (mem_biUnion.mpr ⟨_,inB,hj⟩)
      · have inA : a ∈ M := (mem_insert.mp ha).resolve_left ae
        by_cases be : b = e
        · subst b
          exact Finset.disjoint_right.mpr fun i hi hj => miss i hi (mem_biUnion.mpr ⟨_,inA,hj⟩)
        · exact disj inA ((mem_insert.mp hb).resolve_left be) ne
    have hm := maximal (insert e M) enlarged
    rw [card_insert_of_notMem notin] at hm
    omega

end Erdos66QuadraticSections

#print axioms Erdos66QuadraticSections.quadratic_section_card
#print axioms Erdos66QuadraticSections.transverse_fibre
#print axioms Erdos66QuadraticSections.surviving_label_pairs
#print axioms Erdos66QuadraticSections.three_label_cover
