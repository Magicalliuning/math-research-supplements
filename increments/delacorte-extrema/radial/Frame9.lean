import Grid
import Locations

namespace DelacorteRadialBound
open Finset
variable {n : ℕ}

/-- The earlier all-orders symmetry result uses the unordered integer score.
The platform computes half the ordered natural sum on the inverse layout. -/
theorem unordered (q : Label n ≃ Cell n) : siteScore q = (GridR1.score q).toNat := by
  let f (i j : Label n) := if i < j then GridR1.weight i j * GridR1.distSq (q i) (q j) else 0
  have one (i j : Label n) :
      (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (q i) (q j) = f i j + f j i := by
    rcases lt_trichotomy i j with lt|eq|gt
    · simp only [f,if_pos lt,if_neg (not_lt.mpr lt.le),add_zero]
      rfl
    · subst j; simp [f,dst]
    · simp only [f,if_neg (not_lt.mpr gt.le),if_pos gt,zero_add]
      rw [Nat.gcd_comm,show dst (q i) (q j) = dst (q j) (q i) by unfold dst; ring]
      rfl
  have eq : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [as_nat]
  simp only [one,sum_add_distrib,eq]
  change ((GridR1.score q + GridR1.score q).toNat / 2) = _
  omega

theorem move_exact (hn : 3 ≤ n) (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n))
    (a : GridR1.PreservesGCD g) (b : GridR1.PreservesDistance h) (q : Label n ≃ Cell n) :
    siteScore ((g.symm.trans q).trans h) = siteScore q := by
  rw [unordered,unordered,(GridR1.allOrders n hn g h).mpr ⟨a,b⟩ q]

namespace Nine
abbrev Layout := Label 9 ≃ Cell 9

def orient (t : Fin 9) := if t = 0 then Equiv.refl (Fin 9) else Fin.revPerm
def place (a : Cell 9) := Equiv.prodCongr (orient a.1) (orient a.2)
def swap := Equiv.prodComm (Fin 9) (Fin 9)

theorem choose (a : Cell 9) (h : corner a) : place a a = (0,0) := by
  have z : ∀ i : Fin 9, i = 0 ∨ i = 8 → orient i i = 0 := by decide +kernel
  exact Prod.ext (z _ h.1) (z _ h.2)

theorem axis : ∀ i a b : Fin 9, (((orient i a).val : ℤ) - (orient i b).val)^2 =
    ((a.val : ℤ) - b.val)^2 := by decide +kernel

theorem iso (a : Cell 9) : GridR1.PreservesDistance (place a) := by
  intro i j
  exact congrArg₂ (· + ·) (axis a.1 i.1 j.1) (axis a.2 i.2 j.2)

theorem kept (h : Equiv.Perm (Cell 9)) (p : GridR1.PreservesDistance h) (q : Layout) :
    siteScore (q.trans h) = siteScore q :=
  move_exact (by decide : 3 ≤ 9) (Equiv.refl _) h (fun _ _ _ => rfl) p q

theorem swap_isometry : GridR1.PreservesDistance swap := by
  intro i j
  exact add_comm _ _

def near : Finset (Cell 9) :=
  {(0,1),(0,7),(1,0),(1,8),(7,0),(7,8),(8,0),(8,1),(8,7),(8,8)}
def far : Finset (Cell 9) := {(0,1),(0,7),(0,8),(1,8),(7,8)}
def normal (q : Layout) : Prop := q 59 = (0,0) ∧
  ((q 71 = (0,8) ∧ q 79 ∈ near) ∨ (q 71 = (8,8) ∧ q 79 ∈ far))

theorem canonical (q : Layout) (t : 298864 ≤ siteScore q) :
    ∃ r : Layout, normal r ∧ siteScore r = siteScore q := by
  let r := q.trans (place (q 59))
  have eq : siteScore r = siteScore q := kept _ (iso _) _
  have c : r 59 = (0,0) := choose _ (location9 q t).1
  have b := (location9 r (by omega)).2.1
  have a := (location9 r (by omega)).2.2
  have u : r 71 ≠ (0,0) := c ▸ r.injective.ne (by decide : (71 : Label 9) ≠ 59)
  have v : r 79 ≠ (0,0) := c ▸ r.injective.ne (by decide : (79 : Label 9) ≠ 59)
  have w := r.injective.ne (by decide : (79 : Label 9) ≠ 71)
  have cases' : ∀ y : Cell 9, corner y → y ≠ (0,0) →
      y = (0,8) ∨ y = (8,0) ∨ y = (8,8) := by unfold corner; decide +kernel
  have aux1 : ∀ y : Cell 9, rim y → y ≠ (0,0) → y ≠ (0,8) → y ∈ near := by
    unfold rim corner; decide +kernel
  have aux2 : ∀ y : Cell 9, rim y → y ≠ (0,0) → y ≠ (8,0) → swap y ∈ near := by
    unfold rim corner; decide +kernel
  have aux3 : ∀ y : Cell 9, rim y → y ≠ (0,0) → y ≠ (8,8) → y ∈ far ∨ swap y ∈ far := by
    unfold rim corner; decide +kernel
  have eq' : siteScore (r.trans swap) = siteScore q := (kept _ swap_isometry r).trans eq
  have c' : (r.trans swap) 59 = (0,0) := by rw [Equiv.trans_apply,c];rfl
  rcases cases' _ b u with h|h|h
  · rw [h] at w
    exact ⟨r,⟨c,.inl ⟨h,aux1 _ a v w⟩⟩,eq⟩
  · rw [h] at w
    exact ⟨r.trans swap,⟨c',.inl ⟨by rw [Equiv.trans_apply,h];rfl,aux2 _ a v w⟩⟩,eq'⟩
  · rw [h] at w
    rcases aux3 _ a v w with l|l
    · exact ⟨r,⟨c,.inr ⟨h,l⟩⟩,eq⟩
    · exact ⟨r.trans swap,⟨c',.inr ⟨by rw [Equiv.trans_apply,h];rfl,l⟩⟩,eq'⟩

theorem exact_reduction :
    OMA.S_oeis_a261177.a 9 ≤ 298864 ↔
    ∀ q : Layout, normal q → siteScore q ≤ 298864 := by
  constructor
  · intro cap q _
    let σ : Equiv.Perm (Cell 9) := q.symm.trans finProdFinEquiv.symm
    have e : siteScore q = OMA.S_oeis_a261177.val 9 (fun p => (finProdFinEquiv (σ p)).val+1) := by
      simp only [siteScore,σ,Equiv.trans_apply,Equiv.apply_symm_apply]
    rw [e]
    exact le_trans (le_sup (f:=fun σ : Equiv.Perm (Cell 9) =>
      OMA.S_oeis_a261177.val 9 (fun p => (finProdFinEquiv (σ p)).val+1)) (mem_univ σ)) cap
  intro cap
  apply Finset.sup_le
  intro σ _
  let q : Layout := (σ.trans finProdFinEquiv).symm
  change siteScore q ≤ 298864
  by_contra! bad
  obtain ⟨r,t,e⟩ := canonical q bad.le
  exact bad.not_ge (e ▸ cap r t)

theorem count_frames : near.card = 10 ∧ far.card = 5 := by decide +kernel
end Nine
end DelacorteRadialBound
#check DelacorteRadialBound.Nine.exact_reduction
#print axioms DelacorteRadialBound.Nine.canonical
#print axioms DelacorteRadialBound.Nine.exact_reduction
#print axioms DelacorteRadialBound.Nine.count_frames
