import NestedTests

/- A folded price table on an arbitrary square. This propagates local
   inequalities to every seat, including across distinct radii. -/
namespace DelacorteRadialBound.Pack.FoldGrid
open Finset Nested
variable {n : ℕ}

def inward (t : Fin n) := min t t.rev
def rep (s : Cell n) : Cell n :=
  if inward s.1 ≤ inward s.2 then (inward s.1,inward s.2) else (inward s.2,inward s.1)
def triangle (s : Cell n) := s.1 ≤ s.2 ∧ 2*s.2.val < n

theorem small (t : Fin n) : 2*(inward t).val < n := by
  have h : t.rev.val = n - (t.val+1) := by rfl
  have a := Fin.le_iff_val_le_val.mp (min_le_left t t.rev)
  have b := Fin.le_iff_val_le_val.mp (min_le_right t t.rev)
  unfold inward
  omega

theorem inside (s : Cell n) : triangle (rep s) := by
  unfold rep
  split
  · rename_i h; exact ⟨h,small _⟩
  · rename_i h; exact ⟨(not_le.mp h).le,small _⟩

theorem fold_sq (t : Fin n) : coord n (inward t) ^ 2 = coord n t ^ 2 := by
  have h : t.rev.val = n - (t.val+1) := by rfl
  have neg : coord n t.rev = -coord n t := by unfold coord;omega
  unfold inward
  rcases le_total t t.rev with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,neg,neg_sq]

theorem radial (s : Cell n) : radius n (rep s) = radius n s := by
  unfold radius rep
  split <;> simp only [fold_sq,add_comm]

variable [NeZero n]
def mirrored (b : Band n) :=
  ∀ j ∈ range b.count, ∀ t : Fin n,
    get b.X.rows j (inward t).val = get b.X.rows j t.val ∧
    get b.Y.rows j t.val = get b.X.rows j t.val

omit [NeZero n] in
theorem grant (b : Band n) (good : mirrored b) (i : Label n) (s : Cell n) :
    b.grant i (rep s) = b.grant i s := by
  unfold Band.grant
  by_cases h : b.index i < b.count
  · rw [if_pos h,if_pos h]
    have f := good (b.index i) (mem_range.mpr h)
    unfold rep
    split
    · simp only [(f s.1).1,(f (inward s.2)).2,(f s.2).1,(f s.2).2]
    · simp only [(f s.2).1,(f (inward s.1)).2,(f s.1).1,(f s.2).2,add_comm]
  rw [if_neg h,if_neg h]

omit [NeZero n] in
theorem cover (p : Projection n) (T : ℕ)
    (good : ∀ j, mirrored (p.bank j).base)
    (u : Label n → ℤ) (v : Cell n → ℤ)
    (cost : ∀ s, v (rep s) = v s) (ok : Label n → Cell n → Prop)
    (allowed : ∀ i s, ok i s → ok i (rep s))
    (w : ∀ i s, triangle s → ok i s → (p.test T).gain i s ≤ u i + v s) :
    ∀ i s, ok i s → (p.test T).gain i s ≤ u i + v s := by
  intro i s h
  have t := w i (rep s) (inside s) (allowed i s h)
  simp only [Projection.test,radial,cost] at t ⊢
  rw [sum_congr rfl (fun j _ => grant (p.bank j).base (good j) i s)] at t
  exact t

theorem transfer (p : Projection n) (T : ℕ) (valid : p.valid)
    (good : ∀ j, mirrored (p.bank j).base)
    (u : Label n → ℤ) (v : Cell n → ℤ)
    (cost : ∀ s, v (rep s) = v s) (ok : Label n → Cell n → Prop)
    (allowed : ∀ i s, ok i s → ok i (rep s))
    (w : ∀ i s, triangle s → ok i s → (p.test T).gain i s ≤ u i + v s)
    (total : (∑ i, u i) + (∑ s, v s) < (p.test T).target)
    (q : Label n ≃ Cell n) (ob : obey p.pins q) (fit : ∀ i, ok i (q i)) :
    siteScore q ≤ T := by
  have price : (p.test T).refutes ok := ⟨u,v,cover p T good u v cost ok allowed w,total⟩
  by_contra! high
  exact ((p.test T).restricted ok q).mp price q fit (p.necessary valid q ob T high)

end DelacorteRadialBound.Pack.FoldGrid
#print axioms DelacorteRadialBound.Pack.FoldGrid.inside
#print axioms DelacorteRadialBound.Pack.FoldGrid.radial
#print axioms DelacorteRadialBound.Pack.FoldGrid.cover
#print axioms DelacorteRadialBound.Pack.FoldGrid.transfer
