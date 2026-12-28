import Slabs

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory
variable {u : ℕ → P} {n i j : ℕ} {t : ℝ}

def flow (F : ℝ → ℝ) (p q : P) (t : ℝ) :=
  (Set.Ioc p.y q.y).indicator (fun h => F h * atX p q h) t -
  (Set.Ioc q.y p.y).indicator (fun h => F h * atX p q h) t

theorem Polygon.inner (r : Polygon u n) (hi : i<n) (hj : j<n) (ne : i≠j)
    (e : ((u i).y<t ∧ t<(u (i+1)).y) ∨ ((u (i+1)).y<t ∧ t<(u i).y)) :
    0 < D u j (hit (u i) (u (i+1)) t) := by
  have d : (u i).y≠(u (i+1)).y := by rcases e with ⟨a,b⟩|⟨a,b⟩ <;> linarith
  let v := (t-(u i).y)/((u (i+1)).y-(u i).y)
  have g : 0<v ∧ v<1 := by
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · have s := sub_pos.mpr (a.trans b)
      exact ⟨div_pos (sub_pos.mpr a) s,(div_lt_iff₀ s).mpr (by linarith)⟩
    have s := sub_neg.mpr (a.trans b)
    exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr b) s,(div_lt_iff_of_neg s).mpr (by linarith)⟩
  rw [interp d,mixD]
  have z := r.separate j hj i hi ne.symm
  rcases lt_or_ge 0 (D u j (u i)) with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr g.2) h)
      (mul_nonneg g.1.le (r.side j hj (i+1) hi))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr g.2.le) (r.side j hj i hi.le))
    (mul_pos g.1 (by linarith only [h,z]))

theorem Polygon.unique (r : Polygon u n) (hi : i<n) (hj : j<n)
    (a : ((u i).y<t ∧ t<(u (i+1)).y) ∨ ((u (i+1)).y<t ∧ t<(u i).y))
    (b : ((u j).y<t ∧ t<(u (j+1)).y) ∨ ((u (j+1)).y<t ∧ t<(u j).y))
    (same : ((u i).y<t ↔ (u j).y<t)) : i=j := by
  by_contra ne
  have h := r.inner hi hj ne a
  have g := r.inner hj hi (Ne.symm ne) b
  have d : (u i).y≠(u (i+1)).y := by rcases a with ⟨w,z⟩|⟨w,z⟩ <;> linarith
  have e : (u j).y≠(u (j+1)).y := by rcases b with ⟨w,z⟩|⟨w,z⟩ <;> linarith
  rw [D,hit,atSide e] at h
  rw [D,hit,atSide d] at g
  rcases a with ⟨s,w⟩|⟨s,w⟩ <;> rcases b with ⟨p,q⟩|⟨p,q⟩
  · linarith only [pos_of_mul_pos_right h (sub_nonneg.mpr (p.trans q).le),
      pos_of_mul_pos_right g (sub_nonneg.mpr (s.trans w).le)]
  · exact q.not_ge (same.mp s).le
  · exact w.not_ge (same.mpr p).le
  · linarith only [neg_of_mul_pos_right h (sub_nonpos.mpr (p.trans q).le),
      neg_of_mul_pos_right g (sub_nonpos.mpr (s.trans w).le)]

theorem Polygon.regular (r : Polygon u n) (nt : t ∉ levels u n) (F : ℝ → ℝ) :
    F t * width u n t = ∑ i ∈ Finset.range n, flow F (u i) (u (i+1)) t := by
  have ne (j : ℕ) (hj : j≤n) : t≠(u j).y := fun e => nt (e.symm ▸ level u hj)
  have pairs (j : ℕ) (hj : j<n) (d : t ∈ Set.Ioc (u j).y (u (j+1)).y) :
      (u j).y<t ∧ t<(u (j+1)).y := ⟨d.1,lt_of_le_of_ne d.2 (ne _ hj)⟩
  have flips (j : ℕ) (hj : j<n) (d : t ∈ Set.Ioc (u (j+1)).y (u j).y) :
      (u (j+1)).y<t ∧ t<(u j).y := ⟨d.1,lt_of_le_of_ne d.2 (ne _ hj.le)⟩
  by_cases e : ∃ x ∈ levels u n, ∃ y ∈ levels u n, x<y ∧ x≤t ∧ t≤y
  · obtain ⟨l,h,c,f⟩ := brackets u n t e
    obtain ⟨i,j,hi,hj,d,w,z⟩ := c.formula r
    have x := lt_of_le_of_ne f.1 (fun g => nt (g ▸ c.lower))
    have y := lt_of_le_of_ne f.2 (fun g => nt (g.symm ▸ c.upper))
    have a : (u (i+1)).y<t ∧ t<(u i).y := ⟨lt_of_le_of_lt d.1 x,lt_of_lt_of_le y d.2⟩
    have b : (u j).y<t ∧ t<(u (j+1)).y := ⟨lt_of_le_of_lt w.1 x,lt_of_lt_of_le y w.2⟩
    unfold flow
    rw [z t f,mul_sub,Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (u j).y (u (j+1)).y from ⟨b.1,b.2.le⟩)]
      intro k hk diff
      have g := Finset.mem_range.mp hk
      apply Set.indicator_of_notMem
      intro inside
      have v := pairs k g inside
      exact diff (r.unique g hj (Or.inl v) (Or.inl b) (iff_of_true v.1 b.1))
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (u (i+1)).y (u i).y from ⟨a.1,a.2.le⟩)]
      intro k hk diff
      have g := Finset.mem_range.mp hk
      apply Set.indicator_of_notMem
      intro inside
      have v := flips k g inside
      exact diff (r.unique g hi (Or.inr v) (Or.inr a) (iff_of_false v.2.not_gt a.2.not_gt))
  have empty : slice u n t=∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x h
    obtain ⟨⟨i,hi,li⟩,j,hj,lj⟩ := (show Body u n ⟨x,t⟩ from h).heights
    exact e ⟨_,level u hi,_,level u hj,lt_of_le_of_lt li (lt_of_le_of_ne lj (ne _ hj)),li,lj⟩
  simp only [width,empty,measure_empty,ENNReal.toReal_zero,mul_zero]
  symm
  apply Finset.sum_eq_zero
  intro i hi
  have g := Finset.mem_range.mp hi
  have h1 : t ∉ Set.Ioc (u i).y (u (i+1)).y := fun h =>
    e ⟨_,level u g.le,_,level u g,h.1.trans_le h.2,h.1.le,h.2⟩
  have h2 : t ∉ Set.Ioc (u (i+1)).y (u i).y := fun h =>
    e ⟨_,level u g,_,level u g.le,h.1.trans_le h.2,h.1.le,h.2⟩
  rw [flow,Set.indicator_of_notMem h1,Set.indicator_of_notMem h2,sub_zero]

end
end Chord
