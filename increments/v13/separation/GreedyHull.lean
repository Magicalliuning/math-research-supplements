import Through

/-!
Compress a rooted family by growing the hull of an ordered subset.
At each stage either all support functions are approximated to the
specified distance, or the first uncovered label gives another step.
-/
open Set
noncomputable section
namespace V13.Separation
open V13.Orbit

variable {ι : Type} {X : ι → E} {r : ι} {p : ι → ι} {D : ℝ} {m : ℕ}

def allowed (X : ι → E) (r : ι) (p : ι → ι) :=
  ∀ i, i ≠ r → ‖X i‖^2 ≤ inner ℝ (X i) (X (p i))

def approx (X : ι → E) (f : Fin (m+1) → ι) (D : ℝ) (i : ι) :=
  ∀ u : E, ∃ j, inner ℝ u (X i-X (f j)) ≤ D*‖u‖

def grows (X : ι → E) (f : Fin (m+1) → ι) (D : ℝ) :=
  ∀ i, i ≠ 0 → ∃ u : E, ∀ j, j < i → D*‖u‖ < inner ℝ u (X (f i)-X (f j))

def follows (X : ι → E) (f : Fin (m+1) → ι) (D : ℝ) :=
  ∀ i, i ≠ 0 → ∃ j, j < i ∧
    ‖X (f i)‖^2 - inner ℝ (X (f i)) (X (f j)) ≤ D*‖X (f i)‖

theorem radius (tree : rooted r p) (ok : allowed X r p) (i : ι) :
    ‖X i‖ ≤ ‖X r‖ := by
  obtain ⟨rank,h⟩ := tree
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases e : i=r
    · rw [e]
    have le : ‖X i‖ ≤ ‖X (p i)‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      have q := sq_nonneg ‖X i-X (p i)‖
      rw [norm_sub_sq_real] at q
      linarith only [q,ok i e]
    exact le.trans (ih _ (h i e))

theorem appendStep {f : Fin (m+1) → ι} (h : follows X f D) (x : ι)
    (hit : ∃ j, ‖X x‖^2 - inner ℝ (X x) (X (f j)) ≤ D*‖X x‖) :
    follows X (Fin.snoc f x) D := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    intro _
    obtain ⟨j,hj⟩ := hit
    refine ⟨j.castSucc,Fin.castSucc_lt_last _,?_⟩
    rw [Fin.snoc_last,Fin.snoc_castSucc]
    exact hj
  | cast i =>
    intro ne
    have nz : i ≠ 0 := fun e => ne (by rw [e];rfl)
    obtain ⟨j,lt,hh⟩ := h i nz
    refine ⟨j.castSucc,Fin.castSucc_lt_castSucc_iff.mpr lt,?_⟩
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    exact hh

theorem appendGrows {f : Fin (m+1) → ι} (h : grows X f D) {x : ι}
    (out : ¬approx X f D x) : grows X (Fin.snoc f x) D := by
  unfold approx at out
  push Not at out
  intro i
  induction i using Fin.lastCases with
  | last =>
    intro _
    obtain ⟨u,hu⟩ := out
    refine ⟨u,fun j => ?_⟩
    induction j using Fin.lastCases with
    | last => exact fun bad => False.elim (lt_irrefl _ bad)
    | cast j =>
      intro _
      rw [Fin.snoc_last,Fin.snoc_castSucc]
      exact hu j
  | cast i =>
    intro ne
    obtain ⟨u,hu⟩ := h i (fun e => ne (by rw [e];rfl))
    refine ⟨u,fun j => ?_⟩
    induction j using Fin.lastCases with
    | last => exact fun bad => False.elim ((Fin.castSucc_lt_last i).not_gt bad)
    | cast j =>
      intro lt
      rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact hu j (Fin.castSucc_lt_castSucc_iff.mp lt)

theorem appendCover {f : Fin (m+1) → ι} (h : ∀ i, approx X f D i) (x i : ι) :
    approx X (Fin.snoc f x) D i := by
  intro u
  obtain ⟨j,le⟩ := h i u
  exact ⟨j.castSucc,by rw [Fin.snoc_castSucc];exact le⟩

theorem growDistance {f : Fin (m+1) → ι} (h : grows X f D) {i j : Fin (m+1)} (ji : j < i) :
    D < ‖X (f i) - X (f j)‖ := by
  obtain ⟨u,hu⟩ := h i (ne_of_gt ((Fin.zero_le j).trans_lt ji))
  have le := (hu j ji).trans_le ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  by_contra! bad
  exact le.not_ge (by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left bad (norm_nonneg _))

variable [Fintype ι]

theorem nextPoint (tree : rooted r p) (ok : allowed X r p) (nn : 0 ≤ D)
    {f : Fin (m+1) → ι} (hr : f 0 = r) (miss : ¬∀ i, approx X f D i) :
    ∃ x, ¬approx X f D x ∧ ∃ j,
      ‖X x‖^2 - inner ℝ (X x) (X (f j)) ≤ D*‖X x‖ := by
  classical
  obtain ⟨rank,dec⟩ := tree
  let S := Finset.univ.filter fun i => ¬approx X f D i
  have mem (i) : i ∈ S ↔ ¬approx X f D i := by simp [S]
  push Not at miss
  obtain ⟨i,hi⟩ := miss
  obtain ⟨x,hx,best⟩ := Finset.exists_min_image S rank ⟨i,(mem _).mpr hi⟩
  have ne : x ≠ r := by
    intro e
    apply (mem x).mp hx
    intro u
    exact ⟨0,by rw [hr,e,sub_self,inner_zero_right];exact mul_nonneg nn (norm_nonneg _)⟩
  have prev : approx X f D (p x) :=
    by_contra fun bad => (dec x ne).not_ge (best _ ((mem _).mpr bad))
  obtain ⟨j,hj⟩ := prev (X x)
  rw [inner_sub_right] at hj
  exact ⟨x,(mem _).mp hx,j,by linarith only [hj,ok x ne]⟩

theorem greedy (tree : rooted r p) (ok : allowed X r p) (nn : 0 ≤ D) (m : ℕ) :
    (∃ f : Fin (m+1) → ι, f 0 = r ∧ follows X f D ∧ ∀ i, approx X f D i) ∨
    (∃ f : Fin (m+2) → ι, f 0 = r ∧ follows X f D ∧ grows X f D) := by
  have more (j : ℕ) (f : Fin (j+1) → ι) (hr : f 0 = r) (fo : follows X f D)
      (g : grows X f D) :
      (∃ f : Fin (j+1) → ι, f 0 = r ∧ follows X f D ∧ ∀ i, approx X f D i) ∨
      (∃ f : Fin (j+2) → ι, f 0 = r ∧ follows X f D ∧ grows X f D) := by
    by_cases done : ∀ i, approx X f D i
    · exact Or.inl ⟨f,hr,fo,done⟩
    obtain ⟨x,out,hit⟩ := nextPoint tree ok nn hr done
    exact Or.inr ⟨Fin.snoc f x,by rw [Fin.snoc_apply_zero,hr],
      appendStep fo x hit,appendGrows g out⟩
  induction m with
  | zero =>
    exact more 0 (fun _ => r) rfl (fun i h => (h (by omega)).elim)
      (fun i h => (h (by omega)).elim)
  | succ m ih =>
    rcases ih with ⟨f,hr,fo,c⟩|⟨f,hr,fo,g⟩
    · have h : ‖X r‖^2 - inner ℝ (X r) (X (f 0)) ≤ D*‖X r‖ := by
        rw [hr,real_inner_self_eq_norm_sq,sub_self]
        exact mul_nonneg nn (norm_nonneg _)
      exact Or.inl ⟨Fin.snoc f r,by rw [Fin.snoc_apply_zero,hr],
        appendStep fo r ⟨0,h⟩,appendCover c r⟩
    exact more _ f hr fo g

end V13.Separation
#print axioms V13.Separation.radius
#print axioms V13.Separation.growDistance
#print axioms V13.Separation.greedy
