import Counter

open Set MeasureTheory
noncomputable section
namespace V13.Cut
variable {S : Set E} {X Y Z u : E} {b : ℝ}

def left (K : Set E) (b : ℝ) (u : E) := K ∩ {x | aff b u x ≤ 0}
def right (K : Set E) (b : ℝ) (u : E) := K ∩ {x | 0 ≤ aff b u x}

theorem affCombo {p q : ℝ} (e : p+q=1) :
    aff b u (p • X+q • Y) = p*aff b u X + q*aff b u Y := by
  simp only [aff,inner_add_right,real_inner_smul_right]
  linarith only [congrArg (fun t => t*b) e]

theorem leftC (cv : Convex ℝ S) : Convex ℝ (left S b u) := by
  rintro x ⟨hx,a⟩ y ⟨hy,c⟩ p q hp hq e
  refine ⟨cv hx hy hp hq e,?_⟩
  change aff b u _ ≤ 0
  rw [affCombo e]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp a) (mul_nonpos_of_nonneg_of_nonpos hq c)

theorem rightC (cv : Convex ℝ S) : Convex ℝ (right S b u) := by
  rintro x ⟨hx,a⟩ y ⟨hy,c⟩ p q hp hq e
  refine ⟨cv hx hy hp hq e,?_⟩
  change 0 ≤ aff b u _
  rw [affCombo e]
  exact add_nonneg (mul_nonneg hp a) (mul_nonneg hq c)

theorem sides (K : Set E) (b : ℝ) (u : E) :
    left K b u ∪ right K b u = K := by
  ext x
  exact ⟨fun h => h.elim And.left And.left,fun h =>
    (le_total (aff b u x) 0).imp (And.intro h) (And.intro h)⟩

theorem cAff (b : ℝ) (u : E) : Continuous (aff b u) :=
  continuous_const.add (continuous_const.inner continuous_id)

theorem closedL (c : IsCompact S) : IsCompact (left S b u) :=
  c.inter_right (isClosed_le (cAff b u) continuous_const)
theorem closedR (c : IsCompact S) : IsCompact (right S b u) :=
  c.inter_right (isClosed_le continuous_const (cAff b u))

theorem exceptional (hx : X ∈ S) (other : (S \ {X}).Nonempty)
    (ok : ∀ x ∈ S, x ≠ X → 0 ≤ aff b u x) (z : Z ∈ convexHull ℝ S) :
    ∃ p q : ℝ, ∃ Y ∈ convexHull ℝ S, 0 ≤ p ∧ 0 ≤ q ∧ p+q=1 ∧
      p • X + q • Y = Z ∧ 0 ≤ aff b u Y := by
  have sub : S \ {X} ⊆ {x | 0 ≤ aff b u x} :=
    fun x h => ok x h.1 h.2
  have cv : Convex ℝ {x | 0 ≤ aff b u x} := by
    intro x a y c p q hp hq e
    change 0 ≤ aff b u _
    rw [affCombo e]
    exact add_nonneg (mul_nonneg hp a) (mul_nonneg hq c)
  have join : Z ∈ convexJoin ℝ {X} (convexHull ℝ (S \ {X})) := by
    rw [← convexHull_insert other,insert_sdiff_singleton,insert_eq_of_mem hx]
    exact z
  obtain ⟨_,rfl,y,hy,p,q,hp,hq,e,hz⟩ := mem_convexJoin.mp join
  exact ⟨p,q,y,convexHull_mono sdiff_subset hy,hp,hq,e,hz,convexHull_min sub cv hy⟩

theorem shell (hx : X ∈ S) (other : (S \ {X}).Nonempty)
    (ok : ∀ x ∈ S, x ≠ X → 0 ≤ aff b u x) (neg : aff b u X < 0)
    {t : ℝ} (ht : 0 < t) (z : Z ∈ left (convexHull ℝ S) b u)
    (out : Z ∉ tile (left (convexHull ℝ S) b u) (X,t)) :
    (1-t)*aff b u X ≤ aff b u Z := by
  by_contra! bad
  obtain ⟨p,q,y,hy,hp,hq,e,eq,fy⟩ := exceptional hx other ok z.1
  have val : aff b u Z = p*aff b u X + q*aff b u y :=
    eq ▸ affCombo e
  have le : 1-t ≤ p := by
    by_contra! f
    linarith only [mul_lt_mul_of_neg_right f neg,val,bad,mul_nonneg hq fy]
  have sum : (p-(1-t))/t + q/t = 1 := by rw [← add_div]; field_simp; linarith
  let w := ((p-(1-t))/t) • X + (q/t) • y
  have hw : w ∈ convexHull ℝ S := (convex_convexHull ℝ S) (subset_convexHull ℝ _ hx) hy
    (div_nonneg (sub_nonneg.mpr le) ht.le) (div_nonneg hq ht.le) sum
  have recov : H (X,t) w = Z := by
    change (1-t) • X + t • (((p-(1-t))/t) • X + (q/t) • y) = _
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne',
      ← add_assoc,← add_smul,add_sub_cancel,eq]
  have hz : aff b u Z = (1-t)*aff b u X + t*aff b u w :=
    recov ▸ affCombo (sub_add_cancel 1 t)
  have non : aff b u w ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [hz,bad]) ht
  exact out ⟨w,⟨hw,non⟩,recov⟩

end V13.Cut
