import Score

noncomputable section
namespace Paired
open Finset
variable {I J : Type} {A : Tab I} {B : Tab J} {g : Equiv.Perm I} {h : Equiv.Perm J}

def Base (A : Tab I) (i : I) := ∀ j, A i j = 0
def Twin (A : Tab I) (i j : I) := ∀ k l, Apart i j k l → rect A i j k l = 0
def Law (A : Tab I) (g : Equiv.Perm I) (t : ℝ) :=
  ∀ i j k l, Apart i j k l → rect A (g i) (g j) (g k) (g l) = t * rect A i j k l

theorem Law.inv {t : ℝ} (ht : Sign t) (l : Law A g t) : Law A g.symm t := by
  intro i j k m s
  have p := l (g.symm i) (g.symm j) (g.symm k) (g.symm m)
    ⟨g.symm.injective.ne s.1,g.symm.injective.ne s.2.1,g.symm.injective.ne s.2.2.1,
      g.symm.injective.ne s.2.2.2⟩
  simp only [Equiv.apply_symm_apply] at p
  rw [p]
  rcases ht with rfl|rfl <;> ring

theorem Law.twins {t : ℝ} (l : Law A g t) {i j : I} (u : Twin A i j) : Twin A (g i) (g j) := by
  intro k m s
  obtain ⟨k,rfl⟩ := g.surjective k
  obtain ⟨m,rfl⟩ := g.surjective m
  have d : Apart i j k m := by simpa [Apart] using s
  rw [l _ _ _ _ d, u _ _ d, mul_zero]

structure Anchored (A : Tab I) (u v : I) : Prop extends Good A where
  uv : u ≠ v
  left : Base A u
  right : Base A v
  nonneg : ∀ i j, 0 ≤ A i j
  pos : ∃ i j, 0 < A i j

variable {u v : I}

theorem base_rect (a : Good A) (x : Base A u) (y : Base A v) (i j : I) :
    rect A i u j v = A i j := by
  rw [rect,a.sym i v,y,x,x]
  ring

theorem Anchored.notAdd (a : Anchored A u v) : ¬AddTable A := by
  obtain ⟨i,j,p⟩ := a.pos
  rintro ⟨w,hw⟩
  have ij : i ≠ j := by rintro rfl; simp [a.diag] at p
  have iv : i ≠ v := by rintro rfl; simp [a.right j] at p
  have uj : u ≠ j := by rintro rfl; rw [a.sym,a.left] at p; exact lt_irrefl _ p
  rw [← base_rect a.toGood a.left a.right, rect, hw _ _ ij, hw _ _ iv, hw _ _ uj,
    hw _ _ a.uv] at p
  linarith

theorem Anchored.equal (a : Anchored A u v) {i j : I} (t : Twin A i j)
    {k : I} (ik : i ≠ k) (jk : j ≠ k) : A i k = A j k := by
  have useBase (w : I) (b : Base A w) (iw : i ≠ w) (jw : j ≠ w) : A i k = A j k := by
    have q := t k w ⟨ik,iw,jk,jw⟩
    rw [rect, a.sym i w, a.sym j w, b,b] at q
    linarith
  by_cases iu : i = u
  · subst i
    by_cases jv : j = v
    · rw [jv,a.left,a.right]
    exact useBase v a.right a.uv jv
  by_cases ju : j = u
  · subst j
    by_cases iv : i = v
    · rw [iv,a.right,a.left]
    exact useBase v a.right iv a.uv
  exact useBase u a.left iu ju

theorem Anchored.baseOfTwin (a : Anchored A u v) {i j : I} (b : Base A i)
    (t : Twin A i j) : Base A j := by
  intro k
  by_cases ik : i = k
  · subst k; rw [a.sym,b]
  by_cases jk : j = k
  · subst k; exact a.diag j
  rw [← a.equal t ik jk,b]

theorem twinBase {i j : I} (x : Base A i) (y : Base A j) : Twin A i j := by
  intro k l _
  simp [rect,x _,y _]

theorem Anchored.fix (a : Anchored A u v) {t : ℝ} (ht : Sign t) (l : Law A g t)
    (x : Base A (g u)) (y : Base A (g v)) : Fix A g := by
  have m (i j : I) : A (g i) (g j) = t * A i j := by
    by_cases ij : i = j
    · subst j; simp [a.diag]
    by_cases iv : i = v
    · subst i; rw [y,a.right,mul_zero]
    by_cases uj : u = j
    · subst j; rw [a.sym,x,a.sym i u,a.left,mul_zero]
    rw [← base_rect a.toGood x y, l _ _ _ _ ⟨ij,iv,uj,a.uv⟩, base_rect a.toGood a.left a.right]
  rcases ht with rfl|rfl
  · intro i j; rw [m,one_mul]
  obtain ⟨i,j,p⟩ := a.pos
  linarith [a.nonneg (g i) (g j),m i j]

variable [Fintype I] [Fintype J]
theorem lawOfRes {t : ℝ} (r : ∀ i j, res A (g i) (g j) = t * res A i j) : Law A g t := by
  intro i j k l s
  have d : Apart (g i) (g j) (g k) (g l) := by simpa [Apart] using s
  rw [← res_rect _ d, ← res_rect _ s,rect,rect,r,r,r,r]
  ring

def Uneven (A : Tab I) := ∃ i j, row A i ≠ row A j

theorem Anchored.uneven (a : Anchored A u v) : Uneven A := by
  obtain ⟨i,j,p⟩ := a.pos
  have q : 0 < row A i := sum_pos' (fun k _ => a.nonneg i k) ⟨j,mem_univ _,p⟩
  refine ⟨i,u,?_⟩
  have e : row A u = 0 := by simp [row,a.left _]
  exact e ▸ ne_of_gt q

theorem Uneven.nonzero (n : 4 ≤ Fintype.card I) (a : Uneven A) : ∃ i, eff A i ≠ 0 := by
  by_contra! p
  obtain ⟨i,j,ij⟩ := a
  apply ij
  rw [row_eff n A i, row_eff n A j, p,p]

theorem Fix.eff_eq (f : Fix A g) (i : I) : eff A (g i) = eff A i := by
  have e : row A (g i) = row A i := by
    unfold row
    rw [← Equiv.sum_comp g (A (g i))]
    simp only [f _ _]
  rw [eff,eff,e]

theorem restore (a : Good A) (r : Fix (res A) g) (u : ∀ i, eff A (g i) = eff A i) :
    Fix A g := by
  intro i j
  by_cases ij : i = j
  · subst j; rw [a.diag,a.diag]
  have p := r i j
  rw [entry _ (g.injective.ne ij), entry _ ij, z,z,z,z,u,u] at p
  linarith

theorem Fix.res_eq (f : Fix A g) : Fix (res A) g := by
  intro i j
  by_cases e : i = j
  · subst j; simp [res]
  rw [entry _ e,entry _ (g.injective.ne e),f,z,z,z,z,f.eff_eq,f.eff_eq]

theorem separate (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Good A) (b : Good B)
    (na : ¬AddTable A) (ua : Uneven A) (p : Hold A B g h) (f : Fix A g) : Fix B h := by
  apply restore b
  · have w : ∃ i j, res A i j ≠ 0 := by
      by_contra! q; exact na ((additive_iff n a).mpr q)
    obtain ⟨i,j,d⟩ := w
    intro x y
    have q := res_outer n e a b p i j x y
    rw [f.res_eq] at q
    exact mul_left_cancel₀ d q
  · obtain ⟨i,d⟩ := ua.nonzero n
    intro x
    have q := eff_outer n e a b p i x
    rw [f.eff_eq] at q
    exact mul_left_cancel₀ d q

open scoped Classical
def Largest (A : Tab I) : Prop :=
  ∀ i, ¬Base A i → Fintype.card {j // Twin A i j} < Fintype.card {j // Base A j}

theorem byAnchors (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Anchored A u v)
    (b : Good B) (nb : ¬AddTable B)
    (keep : ∀ t, Sign t → Law A g t → Base A (g u) ∧ Base A (g v)) :
    Hold A B g h ↔ Fix A g ∧ Fix B h := by
  refine ⟨fun p => ?_,fun w => fixed w.1 w.2⟩
  obtain ⟨t,ht,r,_⟩ := res_sign n e a.toGood b p a.notAdd nb
  have l := lawOfRes r
  obtain ⟨x,y⟩ := keep t ht l
  have f := a.fix ht l x y
  exact ⟨f,separate n e a.toGood b a.notAdd a.uneven p f⟩

/-- Theorem 2. -/
theorem largest_class (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Anchored A u v)
    (b : Good B) (nb : ¬AddTable B) (c : Largest A) :
    Hold A B g h ↔ Fix A g ∧ Fix B h := by
  apply byAnchors n e a b nb
  intro t _ l
  have x : Base A (g u) := by
    by_contra d
    let f : {j // Base A j} → {j // Twin A (g u) j} :=
      fun j => ⟨g j.val,l.twins (twinBase a.left j.property)⟩
    have inj : Function.Injective f :=
      fun _ _ q => Subtype.ext (g.injective (congrArg Subtype.val q))
    exact (c _ d).not_ge (Fintype.card_le_of_injective f inj)
  exact ⟨x,a.baseOfTwin x (l.twins (twinBase a.left a.right))⟩
end Paired
