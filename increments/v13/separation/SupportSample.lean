import GreedyHull

/-!
A small approximate sample retains one root, a rank-respecting tree,
a simultaneous bound on every support direction, and the maximum radius.
Failure of this relaxation gives separated true vertices in the solid.
-/
open Set V13.Orbit
noncomputable section
namespace V13.Separation

variable {ι : Type} {X : ι → E} {r : ι} {p : ι → ι} {δ : ℝ} {m : ℕ}

def weakEdge (x y : E) (ε : ℝ) := ‖y‖^2 - inner ℝ y x ≤ ε

def support (X : ι → E) (D : ℝ) :=
  ∀ u : E, ∀ i, ∃ j, inner ℝ u (X i) + 3*inner ℝ u (X j) ≤ 3*D*‖u‖

def radii (X : ι → E) (r : ι) := ∀ i, ‖X i‖ ≤ ‖X r‖

def ordered (Y : Fin (m+1) → E) (ε : ℝ) :=
  ∀ i, i ≠ 0 → ∃ j, j < i ∧ weakEdge (Y j) (Y i) ε

structure Sample (Y : Fin (m+1) → E) (δ : ℝ) : Prop where
  nz : Y 0 ≠ 0
  rad : radii Y 0
  tree : ordered Y (δ*‖Y 0‖^2)
  low : support Y (δ*‖Y 0‖)

theorem zeroSupport (h : Body (hull X)) [Fintype ι] : support (spoke X) 0 := by
  intro u i
  obtain ⟨j,q⟩ := opposite h u i
  exact ⟨j,by unfold spoke;linarith only [q]⟩

theorem projectedSupport {D : ℝ} {f : Fin (m+1) → ι} (low : support X 0)
    (near : ∀ i, approx X f D i) : support (X ∘ f) D := by
  intro u i
  obtain ⟨j,hj⟩ := low u (f i)
  obtain ⟨k,hk⟩ := near j (-u)
  rw [norm_neg,inner_neg_left,inner_sub_right] at hk
  exact ⟨k,by simp only [Function.comp_apply];linarith only [hj,hk]⟩

theorem stepFromWorks [Finite ι] {v : ι → E} (h : Shape v) (w : works v r p) :
    allowed (spoke v) r p := by
  intro i n
  have le := (arrow_iff h i (p i)).mp (w i n).2
  have e : v (p i) - v i = spoke v (p i) - spoke v i := by unfold spoke;abel
  unfold blocked at le
  rw [e,inner_sub_right] at le
  change 0 ≤ inner ℝ (spoke v i) (spoke v (p i)) - inner ℝ (spoke v i) (spoke v i) at le
  rwa [real_inner_self_eq_norm_sq,sub_nonneg] at le

theorem orderedSample {f : Fin (m+1) → ι} (nn : 0 ≤ δ)
    (nr : X r ≠ 0) (top : radii X r) (low : support X 0)
    (hr : f 0 = r) (fo : follows X f (δ*‖X r‖)) (near : ∀ i, approx X f (δ*‖X r‖) i) :
    Sample (X ∘ f) δ := by
  refine ⟨by simpa [hr] using nr,fun i => ?_,fun i n => ?_,?_⟩
  · simp only [Function.comp_apply,hr]
    exact top _
  · obtain ⟨j,lt,hj⟩ := fo i n
    refine ⟨j,lt,?_⟩
    simp only [Function.comp_apply,hr,weakEdge]
    apply hj.trans
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (top _) (by positivity)
  simp only [Function.comp_apply,hr]
  exact projectedSupport low near

variable [Fintype ι]

theorem extract (tree : rooted r p) (ok : allowed X r p) (nr : X r ≠ 0)
    (low : support X 0) (nn : 0 ≤ δ) (m : ℕ) :
    (∃ f : Fin (m+1) → ι, f 0 = r ∧ Sample (X ∘ f) δ) ∨
      (∃ f : Fin (m+2) → ι, f 0 = r ∧
        follows X f (δ*‖X r‖) ∧ grows X f (δ*‖X r‖)) := by
  rcases greedy tree ok (mul_nonneg nn (norm_nonneg (X r))) m with ⟨f,hr,fo,near⟩|rest
  · exact Or.inl ⟨f,hr,orderedSample nn nr (radius tree ok) low hr fo near⟩
  exact Or.inr rest

theorem separated {v : ι → E} (h : Shape v) (mono : monoAt (hull v) (v r))
    (nn : 0 ≤ δ) (no : ∀ Y : Fin (m+1) → E, ¬Sample Y δ) :
    ∃ f : Fin (m+2) → ι, f 0 = r ∧ follows (spoke v) f (δ*‖spoke v r‖) ∧
      grows (spoke v) f (δ*‖spoke v r‖) ∧
      ∀ i j, i ≠ j → δ*‖spoke v r‖ < ‖v (f i)-v (f j)‖ := by
  obtain ⟨p,w⟩ := works_of_mono h mono
  have nr := (show spoke v r ≠ 0 from sub_ne_zero.mpr (rootNe h.body mono))
  rcases extract (rankSteps h w) (stepFromWorks h w) nr (zeroSupport h.body) nn m with
      ⟨f,_,s⟩|⟨f,hr,fo,g⟩
  · exact False.elim (no _ s)
  refine ⟨f,hr,fo,g,fun i j ne => ?_⟩
  rw [show v (f i)-v (f j)=spoke v (f i)-spoke v (f j) by unfold spoke;abel]
  rcases ne.lt_or_gt with lt|lt
  · rw [norm_sub_rev];exact growDistance g lt
  exact growDistance g lt

end V13.Separation
#print axioms V13.Separation.projectedSupport
#print axioms V13.Separation.extract
#print axioms V13.Separation.separated
