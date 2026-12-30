import Support

open Set
noncomputable section
namespace V13

/-- Forward walk along a chain of blockers, all points relative to g. -/
inductive Walk (K : Set E) (g : E) : ℕ → E → E → Prop
  | nil {X} (mem : X ∈ K) : Walk K g 0 X X
  | cons {k X Y Z} (mem : X ∈ K) (edge : canStep (X-g) (Y-g))
    (tail : Walk K g k Y Z) : Walk K g (k+1) X Z

variable {K : Set E} {g X Y Z u : E} {n : ℕ}

theorem Walk.start (w : Walk K g n X Y) : X ∈ K := by
  cases w with
  | nil mem => exact mem
  | cons mem _ _ => exact mem

theorem Walk.pad (w : Walk K g n X Y) {m : ℕ} (le : n ≤ m) : Walk K g m X Y := by
  induction m,le using Nat.le_induction with
  | base => exact w
  | succ m _ ih =>
    exact Walk.cons w.start (by simp [canStep]) ih

theorem Walk.cross (w : Walk K g n X Y) (cv : Convex ℝ K)
    (a : 0 ≤ inner ℝ u (X-g)) (b : inner ℝ u (Y-g) < 0) :
    ∃ C ∈ K, inner ℝ u (C-g) = 0 ∧ Walk K g n C Y := by
  induction w with
  | nil _ => exact (a.not_gt b).elim
  | @cons k P Q T mem edge tail ih =>
    rcases lt_or_ge (inner ℝ u (Q-g)) 0 with q|q
    · obtain ⟨C,hC,h0,s⟩ := central cv mem tail.start a q edge
      exact ⟨C,hC,h0,Walk.cons hC s tail⟩
    · obtain ⟨C,hC,h0,s⟩ := ih q b
      exact ⟨C,hC,h0,s.pad (Nat.le_succ _)⟩

theorem Walk.centralTail (w : Walk K g (n+1) X Y) (cv : Convex ℝ K)
    (b : inner ℝ (X-g) (Y-g) < 0) :
    ∃ C ∈ K, inner ℝ (X-g) (C-g) = 0 ∧ Walk K g n C Y := by
  cases w with
  | cons _ e tail => exact tail.cross cv ((sq_nonneg _).trans e) b

variable {ι : Type} [Fintype ι] {v : ι → E}

/-- Any chosen weak blocking tree reaches its root within the vertex budget. -/
theorem rootWalk (h : Shape v) {r : ι} {p : ι → ι} (w : works v r p) (i : ι) :
    ∃ k < Fintype.card ι, Walk (hull v) (centroid (hull v)) k (v r) (v i) := by
  classical
  let g := centroid (hull v)
  let D (j : ι) := Finset.univ.filter (fun l => ‖v l-g‖^2 > ‖v j-g‖^2)
  have inc (j : ι) (ne : j ≠ r) : blocked g (v j) (v (p j)) :=
    (arrow_iff h _ _).mp (w _ ne).2
  have dec (j : ι) (ne : j ≠ r) : (D (p j)).card < (D j).card := by
    have lt := rise (h.inj.ne (w j ne).1) (inc j ne)
    apply Finset.card_lt_card
    constructor
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.trans (Finset.mem_filter.mp hl).2⟩
    · intro rev
      have e := rev (show p j ∈ D j from Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
      exact (lt_irrefl _ (Finset.mem_filter.mp e).2)
  have mem (j) : v j ∈ hull v := subset_convexHull ℝ _ (mem_range_self j)
  have path (m : ℕ) (j) (hj : (D j).card ≤ m) :
      ∃ k ≤ m, Walk (hull v) g k (v r) (v j) := by
    induction m generalizing j with
    | zero =>
      by_cases e : j = r
      · subst j; exact ⟨0,le_rfl,Walk.nil (mem _)⟩
      · exact (Nat.not_lt_zero _ (lt_of_lt_of_le (dec _ e) hj)).elim
    | succ m ih =>
      by_cases e : j = r
      · subst j; exact ⟨0,Nat.zero_le _,Walk.nil (mem _)⟩
      obtain ⟨k,le,P⟩ := ih (p j) (Nat.le_of_lt_succ ((dec j e).trans_le hj))
      have append {t A B} (walk : Walk (hull v) g t A B)
          (edge : canStep (B-g) (v j-g)) : Walk (hull v) g (t+1) A (v j) := by
        induction walk with
        | nil m => exact .cons m edge (.nil (mem _))
        | cons m f _ recT => exact .cons m f (recT edge)
      exact ⟨_,Nat.succ_le_succ le,append P ((step_iff _ _ _).mp (inc j e))⟩
  obtain ⟨k,le,P⟩ := path _ i le_rfl
  have bound : D i ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _,fun rev => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (rev (Finset.mem_univ i))).2
  exact ⟨k,le.trans_lt (by simpa using Finset.card_lt_card bound),P⟩

end V13
