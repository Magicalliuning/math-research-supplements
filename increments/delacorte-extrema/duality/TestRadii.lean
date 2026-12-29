import OrbitCertificate

/- A finite countercheck for replacing an injection by its radii.
Uses the board displayed in the OEIS A261177 example at n=3. -/
namespace DelacorteSparse.Test
open Finset DelacorteRadialBound
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2

abbrev Layout := Label 3 ≃ Cell 3
def literal : Equiv.Perm (Fin 9) :=
  ⟨![4,0,1,2,5,8,7,6,3], ![1,2,3,8,0,4,7,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
def q : Layout := literal.trans (finProdFinEquiv (m:=3) (n:=3)).symm
def changed : Layout := (Equiv.swap 3 5).trans q
def repaired : Layout := (Equiv.swap 2 6).trans changed
def misplaced : Layout := (Equiv.swap 0 1).trans q

def agrees (a b : Layout) := ∀ i : Core 3, a i.val = b i.val
def sameRadii (a b : Layout) := ∀ i, radius 3 (a i) = radius 3 (b i)

theorem examples : sameRadii q changed ∧ sameRadii q repaired ∧
    siteScore q = 180 ∧ siteScore changed = 164 ∧ siteScore repaired = 172 ∧
    siteScore misplaced = 170 ∧ agrees q misplaced ∧ agrees changed repaired := by
  unfold sameRadii agrees
  decide +kernel

def u1 (i : Rest 3) : ℤ := if i.val.val = 1 then 12 else if i.val.val = 2 then 14 else 0
def u2 (i : Rest 3) : ℤ := if i.val.val = 1 then 16 else if i.val.val = 2 then 14 else 0
def u3 (i : Rest 3) : ℤ := if i.val.val = 1 then 6 else if i.val.val = 2 then 14 else 0
def v1 (s : Cell 3) : ℤ := if s = (0,0) then 4 else 0
def v0 (_ : Cell 3) : ℤ := 0

def restrictedEdge (a : Layout) (i : Rest 3) (s : Cell 3) : ℤ :=
  ∑ j : Core 3, (W i.val j.val - 1) * D s (a j.val)

theorem cover (a b : Layout) (eq : agrees a b) (T : ℕ)
    (u : Rest 3 → ℤ) (v : Cell 3 → ℤ)
    (bound : ∀ i : Rest 3, restrictedEdge a i (b i.val) ≤ u i + v (b i.val))
    (budgetOK : fixedPart (restrict a) + 2 * ((∑ i, u i) +
      (∑ s, v s) - ∑ j : Core 3, v (a j.val)) ≤ 2*(T:ℤ)+1) :
    siteScore b ≤ T := by
  have r : restrict b = restrict a := funext fun i => (eq i).symm
  have fix := congrArg fixedPart r
  have perm := Equiv.sum_comp b v
  rw [← Equiv.sum_comp (Equiv.sumCompl (composite (N:=3*3)))
    (fun i => v (b i)),Fintype.sum_sum_type] at perm
  simp only [Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr] at perm
  have same : (∑ j : Core 3, v (b j.val)) = ∑ j : Core 3, v (a j.val) :=
    sum_congr rfl fun j _ => congrArg v (eq j).symm
  rw [same] at perm
  have f (i : Rest 3) : profit (restrict b) i (matched b i) = restrictedEdge a i (b i.val) := by
    unfold profit restrictedEdge
    apply sum_congr rfl
    intro j _
    change _ * D (b i.val) (b j.val) = _
    rw [← eq j]
  have cu := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_add_distrib] at cu
  by_contra! big
  have p := (pair_split b T).mp big
  simp only [f,fix] at p
  linarith

theorem all_q (b : Layout) (h : agrees q b) : siteScore b ≤ 180 := by
  refine cover q b h 180 u1 v1 ?_ (by decide +kernel)
  intro i
  have free : ∀ j : Core 3, q j.val ≠ b i.val := fun j e =>
    i.property ((b.injective ((h j).symm.trans e)) ▸ j.property)
  exact (by decide +kernel : ∀ (i : Rest 3) (s : Cell 3), (∀ j : Core 3, q j.val ≠ s) →
    restrictedEdge q i s ≤ u1 i + v1 s) _ _ free

theorem all_changed (b : Layout) (h : agrees changed b) : siteScore b ≤ 172 := by
  refine cover changed b h 172 u2 v0 ?_ (by decide +kernel)
  intro i
  have free : ∀ j : Core 3, changed j.val ≠ b i.val := fun j e =>
    i.property ((b.injective ((h j).symm.trans e)) ▸ j.property)
  exact (by decide +kernel : ∀ (i : Rest 3) (s : Cell 3), (∀ j : Core 3, changed j.val ≠ s) →
    restrictedEdge changed i s ≤ u2 i + v0 s) _ _ free

theorem frozen_radii (b : Layout) (h : agrees q b) (r : sameRadii misplaced b) :
    siteScore b ≤ 170 := by
  refine cover q b h 170 u3 v0 ?_ (by decide +kernel)
  intro i
  exact (by decide +kernel : ∀ (i : Rest 3) (s : Cell 3),
    radius 3 (misplaced i.val) = radius 3 s → restrictedEdge q i s ≤ u3 i + v0 s)
    _ _ (r i.val)
end DelacorteSparse.Test
#print axioms DelacorteSparse.Test.examples
#print axioms DelacorteSparse.Test.all_q
#print axioms DelacorteSparse.Test.all_changed
#print axioms DelacorteSparse.Test.frozen_radii
