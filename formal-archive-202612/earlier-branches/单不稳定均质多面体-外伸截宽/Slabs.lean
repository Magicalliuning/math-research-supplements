import Sections

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory
variable {u : ℕ → P} {n i j : ℕ} {t l h : ℝ}

def levels (u : ℕ → P) (n : ℕ) := (Finset.range (n+1)).image fun i => (u i).y
theorem level (u : ℕ → P) (hi : i≤n) : (u i).y ∈ levels u n :=
  Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

structure Cell (u : ℕ → P) (n : ℕ) (l h : ℝ) : Prop where
  lower : l ∈ levels u n
  upper : h ∈ levels u n
  gap : l<h
  empty : ∀ y ∈ levels u n, y≤l ∨ h≤y

theorem cells (S : Finset ℝ) (t : ℝ) {x y : ℝ} (a : x ∈ S) (b : y ∈ S)
    (g : x<y) (d : x≤t) (e : t≤y) :
    ∃ l ∈ S, ∃ h ∈ S, l<h ∧ (∀ q ∈ S, q≤l ∨ h≤q) ∧ t ∈ Set.Icc l h := by
  classical
  let I := fun q => q<t ∨ (q=t ∧ x=t)
  have A : I x := by rcases d.eq_or_lt with w|w;exact Or.inr ⟨w,w⟩;exact Or.inl w
  have B : ¬I y := by rintro (h|⟨h,k⟩) <;> linarith
  obtain ⟨l,lo,best⟩ := Finset.exists_max_image (S.filter I) id
    ⟨x,Finset.mem_filter.mpr ⟨a,A⟩⟩
  obtain ⟨h,hi,near⟩ := Finset.exists_min_image (S.filter fun q => ¬I q) id
    ⟨y,Finset.mem_filter.mpr ⟨b,B⟩⟩
  obtain ⟨ll,il⟩ := Finset.mem_filter.mp lo
  obtain ⟨hh,ih⟩ := Finset.mem_filter.mp hi
  have lt : l≤t := il.elim (fun k => k.le) (fun k => k.1.le)
  have ht : t≤h := le_of_not_gt fun k => ih (Or.inl k)
  refine ⟨l,ll,h,hh,lt_of_le_of_ne (lt.trans ht) (fun eq => ih (eq ▸ il)),?_,lt,ht⟩
  intro q hq
  by_cases v : I q
  · exact Or.inl (best q (Finset.mem_filter.mpr ⟨hq,v⟩))
  exact Or.inr (near q (Finset.mem_filter.mpr ⟨hq,v⟩))

theorem brackets (u : ℕ → P) (n : ℕ) (t : ℝ)
    (g : ∃ x ∈ levels u n, ∃ y ∈ levels u n, x<y ∧ x≤t ∧ t≤y) :
    ∃ l h, Cell u n l h ∧ t ∈ Set.Icc l h := by
  obtain ⟨x,hx,y,hy,w,d,e⟩ := g
  obtain ⟨l,hl,h,hh,p,q,w⟩ := cells _ _ hx hy w d e
  exact ⟨l,h,⟨hl,hh,p,q⟩,w⟩

theorem transition (f : ℕ → Prop) (loop : f n ↔ f 0) (a : ∃ i, i≤n ∧ f i)
    (b : ∃ i, i≤n ∧ ¬f i) : ∃ i, i<n ∧ f i ∧ ¬f (i+1) := by
  by_contra! no
  have walk (i j : ℕ) (l : i≤j) (h : j≤n) (e : f i) : f j := by
    induction j, l using Nat.le_induction with
    | base => exact e
    | succ j _ ih => exact no j (by omega) (ih (by omega))
  obtain ⟨i,hi,gi⟩ := a
  obtain ⟨j,hj,gj⟩ := b
  exact gj (walk 0 j (Nat.zero_le _) hj (loop.mp (walk i n hi le_rfl gi)))

theorem Cell.crossings (c : Cell u n l h) (r : Polygon u n) :
    ∃ i j, i<n ∧ j<n ∧ Down (u i) (u (i+1)) l h ∧ Up (u j) (u (j+1)) l h := by
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp c.lower
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp c.upper
  have la := Finset.mem_range.mp ha
  have lb := Finset.mem_range.mp hb
  have x : (u a).y=l := ea
  have y : (u b).y=h := eb
  obtain ⟨i,hi,d,g⟩ := transition (n:=n) (fun i => h≤(u i).y) (by rw [r.last])
    ⟨b,by omega,y.ge⟩ ⟨a,by omega,by rw [x];exact c.gap.not_ge⟩
  obtain ⟨j,hj,w,z⟩ := transition (n:=n) (fun i => (u i).y≤l) (by rw [r.last])
    ⟨a,by omega,x.le⟩ ⟨b,by omega,by rw [y];exact c.gap.not_ge⟩
  exact ⟨i,j,hi,hj,⟨(c.empty _ (level u hi)).resolve_right g,d⟩,w,
    (c.empty _ (level u hj)).resolve_left z⟩

theorem Cell.formula (c : Cell u n l h) (r : Polygon u n) :
    ∃ i j, i<n ∧ j<n ∧ Down (u i) (u (i+1)) l h ∧ Up (u j) (u (j+1)) l h ∧
      ∀ t ∈ Set.Icc l h, width u n t = atX (u j) (u (j+1)) t-atX (u i) (u (i+1)) t := by
  obtain ⟨i,j,hi,hj,d,w⟩ := c.crossings r
  refine ⟨i,j,hi,hj,d,w,?_⟩
  intro t ht
  have e := r.strip hi hj c.gap d w ht
  have point : atX (u i) (u (i+1)) t ∈ slice u n t := crossingPoint hi c.gap (Or.inr d) ht
  rw [e] at point
  rw [width,e,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr point.2)]

end
end Chord
