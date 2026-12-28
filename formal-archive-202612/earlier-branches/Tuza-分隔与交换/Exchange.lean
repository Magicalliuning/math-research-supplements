import Mathlib.Tactic

/- Finite-set part of the simultaneous exchange. Ground elements are
resources, each member of W is one selectable subset of resources. -/
namespace PageExchange
open Finset
variable {E : Type} [DecidableEq E]

def Pack (L : Finset (Finset E)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, u ≠ v → Disjoint u v

def Avoid (L : Finset (Finset E)) (D : Finset E) : Prop :=
  ∀ u ∈ L, Disjoint u D

/-- Only one old member may conflict with each new member.
Injectivity on the requests follows from optimality. -/
theorem simultaneous
    (W M P A : Finset (Finset E)) (D : Finset E)
    (owner : Finset E → Finset E)
    (old : M ⊆ W) (new : P ⊆ W) (pm : Pack M) (pp : Pack P)
    (maximalSize : ∀ L ⊆ W, Pack L → L.card ≤ M.card)
    (anchors : A ⊆ M) (fresh : Disjoint P M)
    (allowed : ∀ u ∈ P, owner u ∈ M ∧ owner u ∉ A)
    (only : ∀ u ∈ P, ∀ v ∈ M, v ≠ owner u → Disjoint u v)
    (md : Avoid M D) (pd : Avoid P D) :
    Set.InjOn owner (↑P : Set (Finset E)) ∧
    ∃ L ⊆ W, Pack L ∧ L.card = M.card ∧ A ⊆ L ∧ P ⊆ L ∧ Avoid L D := by
  let K := P.image owner
  let R := M \ K
  let L := P ∪ R
  have sub : K ⊆ M := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (allowed u hu).1
  have rs : R ⊆ M := sdiff_subset
  have ls : L ⊆ W := union_subset new (Subset.trans rs old)
  have cross : ∀ u ∈ P, ∀ v ∈ R, Disjoint u v := by
    intro u hu v hv
    exact only u hu v (rs hv) (fun h =>
      (mem_sdiff.mp hv).2 (h.symm ▸ mem_image_of_mem owner hu))
  have pl : Pack L := by
    intro u hu v hv ne
    rcases mem_union.mp hu with h | h <;> rcases mem_union.mp hv with j | j
    · exact pp u h v j ne
    · exact cross u h v j
    · exact (cross v j u h).symm
    · exact pm u (rs h) v (rs j) ne
  have au : A ⊆ L := by
    intro u hu
    refine mem_union_right P (mem_sdiff.mpr ⟨anchors hu,?_⟩)
    intro hit
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
    exact (allowed v hv).2 hu
  have dl : Avoid L D := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact pd u h
    · exact md u (rs h)
  have maxc := maximalSize L ls pl
  have eqr : R.card = M.card - K.card := card_sdiff_of_subset sub
  have eql : L.card = P.card + R.card :=
    card_union_of_disjoint (Disjoint.mono_right rs fresh)
  have le : K.card ≤ P.card := card_image_le
  have bound : K.card ≤ M.card := card_le_card sub
  have same : K.card = P.card := by omega
  exact ⟨card_image_iff.mp same, L, ls, pl, by omega, au, subset_union_left, dl⟩

/-- A missing incidence on both rows forces the two specified used
resources and the two free ones in any packing avoiding their base. -/
theorem one_hit (h x y z t : ℕ) (anchor : h = 1)
    (first : h+x=1) (other : y+z=1) (absent : t=0) :
    x = 0 ∧ t = 0 ∧ ((y=1 ∧ z=0) ∨ (y=0 ∧ z=1)) := by omega

theorem opposite (u v w x : ℕ)
    (left : u+v=1) (right : w+x=1)
    (above : 1 ≤ u+w) (below : 1 ≤ v+x) :
    (u=1 ∧ x=1 ∧ v=0 ∧ w=0) ∨ (v=1 ∧ w=1 ∧ u=0 ∧ x=0) := by omega

theorem leave_bound (m k t z : ℕ)
    (size : 3*k ≤ m) (degrees : 2*m ≤ 3*t)
    (few : z ≤ k) : 2*z ≤ t ∧ 2*(t-z) ≥ t := by omega

/-- Arithmetic implication in Shi's Theorem 41, after clearing denominators.
R3 = 3R and A3 = 3R_0 in the manuscript. -/
theorem conditional_coefficient (n t d r s R3 A3 : ℤ)
    (hd : 0 ≤ d) (hr : 0 ≤ r)
    (defR : R3 = 54*n-22*t) (defA : A3 = R3-18*d-6*r)
    (base : t ≤ 2*n+s+4*d) (est : 3*s ≤ 64*A3) :
    1411*t ≤ 3462*n := by omega

#print axioms simultaneous
#print axioms one_hit
#print axioms opposite
#print axioms leave_bound
#print axioms conditional_coefficient
end PageExchange

namespace PageExchange
open Finset
variable {E : Type} [DecidableEq E]

/-- A two-edge payment at every packed member covers its private
neighbours. The second local assumption is the star implication for
the chosen first payment. Both inputs are proved for graphs in the note. -/
theorem full_root
    (W M : Finset (Finset E)) (bad : Finset E → E → Prop)
    (expensive : ∀ C : Finset E, C.card ≤ 2*M.card → ∃ t ∈ W, Disjoint t C)
    (mustUse : ∀ t ∈ W, ∀ e ∈ t, bad t e →
      (∃ p ∈ M, e ∈ p) ∨ (∃ p ∈ M, ∀ q ∈ M, q ≠ p → Disjoint t q))
    (star : ∀ p ∈ M, ∀ x ∈ p, bad p x → ∀ t ∈ W, t ≠ p →
      ∀ e ∈ t, e ∈ p → bad t e → x = e)
    (old : M ⊆ W)
    (localPay : ∀ p ∈ M, ∀ x ∈ p, ∃ C : Finset E, C.card ≤ 2 ∧ x ∈ C ∧
      ∀ t ∈ W, (∀ q ∈ M, q ≠ p → Disjoint t q) → ¬ Disjoint t C) :
    ∃ t ∈ W, ∀ e ∈ t, ¬ bad t e := by
  classical
  by_contra! allBad
  have pay : ∀ p ∈ M, ∃ C : Finset E, C.card ≤ 2 ∧
      (∃ x ∈ p, bad p x ∧ x ∈ C) ∧
      ∀ t ∈ W, (∀ q ∈ M, q ≠ p → Disjoint t q) → ¬ Disjoint t C := by
    intro p hp
    obtain ⟨x,hx,bx⟩ := allBad p (old hp)
    obtain ⟨C,c,xc,v⟩ := localPay p hp x hx
    exact ⟨C,c,⟨x,hx,bx,xc⟩,v⟩
  choose! C cc first only using pay
  have bound : (M.biUnion C).card ≤ 2*M.card := calc
    _ ≤ ∑ p ∈ M, (C p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ M, 2 := sum_le_sum cc
    _ = _ := by simp [mul_comm]
  obtain ⟨t,ht,miss⟩ := expensive _ bound
  have missed (p) (hp : p ∈ M) : Disjoint t (C p) :=
    Disjoint.mono_right (fun _ hy => mem_biUnion.mpr ⟨p,hp,hy⟩) miss
  obtain ⟨e,he,be⟩ := allBad t ht
  rcases mustUse t ht e he be with ⟨p,hp,ep⟩ | ⟨p,hp,h⟩
  · obtain ⟨x,hx,bx,paid⟩ := first p hp
    by_cases same : t = p
    · exact disjoint_left.mp (missed p hp) (same.symm ▸ hx) paid
    · have eq := star p hp x hx bx t ht same e he ep be
      exact disjoint_left.mp (missed p hp) (eq.symm ▸ he) paid
  · exact only p hp t ht h (missed p hp)

#print axioms full_root
end PageExchange
