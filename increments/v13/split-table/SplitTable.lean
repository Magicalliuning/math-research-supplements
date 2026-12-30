import CheckSeries
import TriplesTen
import BatchGlue
import Last24

open Set V13.Gram
noncomputable section
namespace V13.TenTable

abbrev CheckRow := Index × List ℕ × List ℕ

def testPair (r : N) (ts : List (Term 10)) (b : List (Slice 9))
    (u v : BlockData 10) (e : CheckRow) : Bool :=
  let S := make r e.1
  pivots (axialTest (u.localForm S) ts b e.2.1 e.2.2) &&
    pivots (trim (plus (v.localForm S) (combine ts e.2.1)))

theorem blockSymm {u : BlockData 10} (h : Gram.symm u.H) (s : Finset N) :
    Gram.symm (u.localForm s) := (h.scale' 2).plus' (coneSymm _ _ _)

theorem checkRows (r : N) (ts : List (Term 10)) (b : List (Slice 9))
    (u v : BlockData 10) (hu : Gram.symm u.H) (hv : Gram.symm v.H)
    (I : List Index) (L : List CheckRow)
    (all : ∀ i j k : N, i < j → j < k → i ≠ r → j ≠ r → k ≠ r → (i,j,k) ∈ I)
    (indices : L.map Prod.fst = I)
    (pass : L.all (testPair r ts b u v) = true) :
    ∀ s : Finset N, s.card = 4 → r ∈ s → pairPositive ts b (u.localForm s) (v.localForm s) := by
  refine allCases r I all _ ?_
  intro x hx
  rw [← indices,List.mem_map] at hx
  obtain ⟨e,he,rfl⟩ := hx
  have h := List.all_eq_true.mp pass _ he
  unfold testPair at h
  simp only [Bool.and_eq_true] at h
  exact twoBlocks _ _ _ _ e.2.1 e.2.2 (blockSymm hu _) (blockSymm hv _) h.1 h.2

theorem sumZero {m : ℕ} (f : Fin m → BlockData 10)
    (h : ∀ i j, (∑ k, (f k).H i j) = 0) : ∀ X, (∑ k, form X (f k).H) = 0 := by
  intro X
  rw [← sumForm]
  have eq : matrixSum (fun k => (f k).H) = fun _ _ => 0 := funext fun i => funext (h i)
  rw [eq];simp [form]

theorem allSlices (p : Registry.Word 9)
    (cover : ∀ X : Fin 10 → E, (∀ i, -100 ≤ 100*ratio (X 0) (X i) ∧
          100*ratio (X 0) (X i) ≤ 100) →
      ∃ b : List (Slice 9), splitRejected (Family.edgeTerms p) b ∧ inBox X b) :
    Family.reject 9 p := by
  intro v h l inj m arr
  let w := v ∘ l
  have range : Set.range w = Set.range v := by
    rw [show Set.range w = _ from Set.range_comp v l,
      (Finite.surjective_of_injective inj).range_eq,Set.image_univ]
  have eq : hull w = hull v := congrArg (convexHull ℝ) range
  have body : Body (hull w) := by rw [eq];exact h.body
  have shift (j) : Partition.centerLabel w j = V v (l j) := by
    unfold Partition.centerLabel;rw [eq];rfl
  have nz : Partition.centerLabel w 0 ≠ 0 := by
    rw [shift];exact sub_ne_zero.mpr (rootNe h.body m)
  let X := Partition.centerLabel w
  have bounded (i) : -100 ≤ 100*ratio (X 0) (X i) ∧ 100*ratio (X 0) (X i) ≤ 100 := by
    obtain ⟨u,ok⟩ := works_of_mono h m
    have pos := sq_pos_of_pos (norm_pos_iff.mpr nz)
    have top : ‖X i‖ ≤ ‖X 0‖ := by
      unfold X;rw [shift,shift];exact Orbit.rootTop h ok _
    have q : |inner ℝ (X 0) (X i)| ≤ ‖X 0‖^2 := by
      rw [sq]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left top (norm_nonneg _))
    have d : |ratio (X 0) (X i)| ≤ 1 := by
      rw [ratio,abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul];exact q
    constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2]
  obtain ⟨b,s,inside⟩ := cover X bounded
  refine s w body nz ?_ inside
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  simp only [Gram.signed,Gram.lin_one,Gram.lin_sub,inner_sub_right,real_inner_self_eq_norm_sq,shift]
  rw [real_inner_comm,sub_nonpos]
  exact arr _

end V13.TenTable
#print axioms V13.TenTable.checkRows
#print axioms V13.TenTable.allSlices
