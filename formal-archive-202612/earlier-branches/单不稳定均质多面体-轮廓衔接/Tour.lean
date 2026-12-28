import Frame

namespace Border
open Shadow Lens Mesh Real
noncomputable section

variable {ι κ : Type} {v : ι → V} {r : Rim v κ} {c : P} {t : κ} {n : ℕ}

/-- Every projected label, not only a chosen true corner, belongs
to the closed fan over this first-return orbit. -/
theorem Lap.all (l : Lap r c t n) (a : ι) :
    InHull (q r c t) n (align c (pt r t) (v a).p) := by
  have h := radius l.toSides t
  intro i _
  rw [D,q,q,Function.iterate_succ_apply',alignDet h,← rotate]
  exact div_nonneg (r.right _ a) h.le

theorem Lap.fan (l : Lap r c t n) (a : ι) :
    ∃ i, i<n ∧ Triangle O (q r c t i) (q r c t (i+1)) (align c (pt r t) (v a).p) := by
  obtain ⟨i,h,_,w⟩ := l.loop.cover (c:=O) (fun j hj => (l.loop.inside j hj).le) (l.all a)
  exact ⟨i,h,w⟩

theorem positiveOnTri {a b u v x : P} (d : 0 < Shadow.turn O u v)
    (t : Triangle O u v x) (o : 0 < Shadow.turn O a b)
    (g : 0 < Shadow.turn u a b) (h : 0 < Shadow.turn v a b) : 0 < Shadow.turn x a b := by
  have e := weights O u v x a b
  have f : Shadow.turn x u v + Shadow.turn O x v + Shadow.turn O u x =
      Shadow.turn O u v := by unfold Shadow.turn;ring
  have pos : 0 < Shadow.turn x u v ∨ 0 < Shadow.turn O x v ∨ 0 < Shadow.turn O u x := by
    by_contra! bad
    linarith only [f,bad.1,bad.2.1,bad.2.2,d]
  apply pos_of_mul_pos_right _ d.le
  rcases pos with z|z|z
  · linarith only [e,mul_pos z o,mul_nonneg g.le t.2.1,mul_nonneg h.le t.2.2]
  · linarith only [e,mul_nonneg t.1 o.le,mul_pos g z,mul_nonneg h.le t.2.2]
  · linarith only [e,mul_nonneg t.1 o.le,mul_nonneg g.le t.2.1,mul_pos h z]

/-- A missing label would have a supporting side strictly positive on
every orbit point and on the centre, yet zero at the missing point. -/
theorem Lap.reach (l : Lap r c t n) (b : κ) : ∃ i, i<n ∧ r.next^[i] t=b := by
  by_contra! no
  have sz := l.size
  have all (i : ℕ) (hi : i≤n) : r.next^[i] t ≠ b := by
    rcases hi.eq_or_lt with e|e
    · rw [e,l.back];exact no 0 (by omega)
    exact no i e
  have nxt (i : ℕ) (hi : i≤n) : r.next^[i] t ≠ r.next b := by
    by_cases e : i=0
    · rw [e,Function.iterate_zero_apply,← l.back]
      intro eq
      apply no (n-1) (by omega)
      rw [l.prev n (by omega),eq,l.inverse b]
    intro eq
    apply no (i-1) (by omega)
    rw [l.prev i (by omega),eq,l.inverse b]
  let a := align c (pt r t) (pt r b)
  let w := align c (pt r t) (pt r (r.next b))
  have h := radius l.toSides t
  have inside : 0 < Shadow.turn O a w := by
    unfold a w
    rw [alignO h]; exact div_pos (l.inside b) h
  have side (i : ℕ) (hi : i≤n) : 0 < Shadow.turn (q r c t i) a w := by
    unfold q a w
    rw [alignDet h,← rotate]
    exact div_pos (l.off _ _ (all i hi) (nxt i hi)) h
  obtain ⟨i,hi,g⟩ := l.fan (r.i b)
  have e : 0 < Shadow.turn a a w :=
    positiveOnTri (l.loop.inside i hi) g inside (side i hi.le) (side _ hi)
  simp [Shadow.turn] at e

variable [Fintype κ]

theorem Lap.sum (l : Lap r c t n) (f : κ → ℝ) :
    (∑ i ∈ Finset.range n, f (r.next^[i] t)) = ∑ j, f j := by
  apply Finset.sum_bij (fun i _ => r.next^[i] t) (fun _ _ => Finset.mem_univ _)
  · intro i hi j hj
    exact l.unique i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro b _
    obtain ⟨i,h,e⟩ := l.reach b
    exact ⟨i,Finset.mem_range.mpr h,e⟩
  · exact fun _ _ => rfl

theorem Lap.count (l : Lap r c t n) : n=Fintype.card κ := by
  have h := l.sum (fun _ => 1)
  simpa using h

theorem Sides.lap (d : Sides r c) (t : κ) : Lap r c t (Fintype.card κ) := by
  obtain ⟨n,sz,_,ret,uniq⟩ := d.firstReturn t
  have l : Lap r c t n := ⟨d,sz,ret,uniq⟩
  rw [← l.count];exact l

end
end Border
