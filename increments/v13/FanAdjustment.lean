import RadialMean
import Compare

open MeasureTheory Set
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι}

/-- Apply the five-label comparison to the four corners of one actual
cell and an arbitrary mark of the original hull. -/
theorem cellWidth (h : Body (hull v)) (s : Cells v r) {q : E} (hq : q ∈ hull v)
    (u : E) (a b : ℝ)
    (lo : ∀ i ∈ s.val, a ≤ inner ℝ u (v i)) (hi : ∀ i ∈ s.val, inner ℝ u (v i) ≤ b) :
    fraction v s.val * inner ℝ u q ≤ b - (1-fraction v s.val)*a := by
  classical
  let W : Option (↥s.val) → E := fun i => Option.elim i q (fun j => v j.val)
  let J := rest (none : Option (↥s.val))
  have rangeJ : W '' (J : Set (Option (↥s.val))) = v '' (s.val:Set ι) := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | none => exact ((inRest _ _).mp hi rfl).elim
      | some j => exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨some ⟨i,hi⟩,(inRest _ _).mpr (by simp),rfl⟩
  have sub : range W ⊆ hull v := by
    rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact hq
    | some j => exact subset_convexHull ℝ _ (mem_range_self _)
  have card : Fintype.card (Option (↥s.val)) = 5 := by simp [s.property.2.2]
  let emb : ↥J ↪ ↥s.val := ⟨fun i => i.val.get (by
    have ne := (inRest _ _).mp i.property
    cases h : i.val with
    | none => exact (ne h).elim
    | some z => rfl),by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ e
      apply Subtype.ext
      cases a with
      | none => exact ((inRest _ _).mp ha rfl).elim
      | some i =>
        cases b with
        | none => exact ((inRest _ _).mp hb rfl).elim
        | some j => exact congrArg some (show i=j from e)⟩
  have extW : (fun i : ↥J => W i.val) = (fun i : ↥s.val => v i.val) ∘ emb := by
    funext i
    obtain ⟨i,hi⟩ := i
    cases i with
    | none => exact ((inRest _ _).mp hi rfl).elim
    | some x => rfl
  have ai : AffineIndependent ℝ (fun i : ↥J => W i.val) := by
    rw [extW]; exact (cell_independent s).comp_embedding emb
  have cmp := volumeCompare h sub card none ai
  have bound (i : Option (↥s.val)) (ne : i ≠ none) :
      a ≤ inner ℝ u (W i) ∧ inner ℝ u (W i) ≤ b := by
    cases i with
    | none => contradiction
    | some j => exact ⟨lo _ j.property,hi _ j.property⟩
  have f := widthBound cmp u a b (fun i ne => (bound i ne).1) (fun i ne => (bound i ne).2)
  have eq : region W (rest none) = region v s.val := by
    change convexHull ℝ (W '' (J:Set (Option (↥s.val)))) = _
    rw [rangeJ]; rfl
  rw [eq] at f
  exact f

theorem adjustment (h : Body (hull v)) (s : Cells v r) (q : ι)
    (d : E) (B C : ℝ)
    (lo : ∀ i ∈ s.val, C ≤ 2 * inner ℝ d (centerLabel v i))
    (hi : ∀ i ∈ s.val, 2 * inner ℝ d (centerLabel v i) ≤ -B) :
    fraction v s.val * (2*inner ℝ d (centerLabel v q)-C) ≤ -B-C := by
  let z := 2 * inner ℝ d (centroid (hull v))
  have eq (i) : inner ℝ ((2:ℝ) • d) (v i) = 2 * inner ℝ d (centerLabel v i) + z := by
    simp only [z,centerLabel,real_inner_smul_left,inner_sub_right];ring
  have f := cellWidth h s (q:=v q) (subset_convexHull ℝ _ (mem_range_self _))
    ((2:ℝ) • d) (C+z) (-B+z)
    (fun i hi => by rw [eq];linarith only [lo i hi])
    (fun i hs => by rw [eq];linarith only [hi i hs])
  rw [eq] at f
  linarith only [f]

/-- Two-apex dual bound, allowing an extra functional at one specified
tetrahedron of the first fan. The tetrahedron may be absent. -/
theorem compensated [DecidableEq ι] (h : Body (hull v)) (r p q : ι)
    (d e z : E) (t A B C D : ℝ) (T : Finset ι) (has : r ∈ T)
    (lo : ∀ i ∈ T, D ≤ 2*inner ℝ z (centerLabel v i))
    (hi : ∀ i ∈ T, 2*inner ℝ z (centerLabel v i) ≤ -C)
    (fst : ∀ s : Finset ι, s.card = 4 → r ∈ s →
      A ≤ expr (centerLabel v) d t s + if s = T then 2*inner ℝ z (centerLabel v q)-D else 0)
    (snd : ∀ s : Finset ι, s.card = 4 → p ∈ s →
      B ≤ expr (centerLabel v) e (-t) s) :
    A+B+C+D ≤ 0 := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  let cost := 2*inner ℝ z (centerLabel v q)-D
  let bonus (s : Cells v r) := if s.val = T then cost else (0:ℝ)
  have cmp : (∑ s : Cells v r, fraction v s.val * bonus s) ≤ -C-D := by
    by_cases used : ∃ s : Cells v r, s.val = T
    · obtain ⟨s,hs⟩ := used
      rw [Finset.sum_eq_single s]
      · have low : ∀ i ∈ s.val, D ≤ 2*inner ℝ z (centerLabel v i) := by rw [hs]; exact lo
        have high : ∀ i ∈ s.val, 2*inner ℝ z (centerLabel v i) ≤ -C := by rw [hs]; exact hi
        unfold bonus;rw [if_pos hs]
        exact adjustment h s q z C D low high
      · intro y _ ne
        rw [show bonus y = 0 from if_neg (fun h => ne (Subtype.ext (h.trans hs.symm))),mul_zero]
      · simp
    · push Not at used
      have zero (s : Cells v r) : bonus s = 0 := if_neg (used s)
      simp only [zero,mul_zero,Finset.sum_const_zero]
      linarith only [lo r has,hi r has]
  have total := fractionSum h r
  have first := exprMean h r d t
  rw [tsum_fintype] at total first
  have bound : A ≤ 2*t*energy v + ∑ s : Cells v r, fraction v s.val * bonus s := by
    rw [← first,← Finset.sum_add_distrib]
    calc
      A = ∑ s : Cells v r, fraction v s.val * A := by rw [← Finset.sum_mul,total,one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (fst _ s.property.2.2 s.property.1)
          (div_nonneg (cellBody s).pos.le h.pos.le)
  linarith only [bound,cmp,fanBound h p e (-t) B snd]

end V13.Partition
