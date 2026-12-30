import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/- Local lemmas for the boundary argument. A resource is encoded by the
   finite set of members using it. No claim about general Tuza in this file. -/
namespace TuzaBoundary
open Finset
variable {α : Type*}

/-- Three nonempty classes have distinct representatives if all three
    two-class unions contain at least two tips and the total union has
    a third tip outside an initial compatible pair. -/
theorem rainbow (P Q R : α → Prop) {x y w : α}
    (px : P x) (qy : Q y) (xy : x ≠ y) (fresh : P w ∨ Q w ∨ R w)
    (wx : w ≠ x) (wy : w ≠ y) (live : ∃ z, R z)
    (pr : ∃ u, (P u ∨ R u) ∧ u ≠ x) (qr : ∃ u, (Q u ∨ R u) ∧ u ≠ y) :
    ∃ i j k, P i ∧ Q j ∧ R k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  classical
  obtain ⟨z, rz⟩ := live
  by_cases alt : ∃ u, R u ∧ u ≠ x ∧ u ≠ y
  · obtain ⟨u, ru, ux, uy⟩ := alt
    exact ⟨x,y,u,px,qy,ru,xy,ux.symm,uy.symm⟩
  rcases fresh with pw | qw | rw
  · obtain ⟨u,hu,uy⟩ := qr
    by_cases rx : R x
    · exact ⟨w,y,x,pw,qy,rx,wy,wx,xy.symm⟩
    have zy : z = y := by
      by_contra h
      exact alt ⟨z,rz,fun e => rx (e ▸ rz),h⟩
    subst z
    rcases hu with qu | ru
    · by_cases uw : u = w
      · exact ⟨x,u,y,px,qu,rz,uw.symm ▸ wx.symm,xy,uy⟩
      exact ⟨w,u,y,pw,qu,rz,Ne.symm uw,wy,uy⟩
    exact False.elim (alt ⟨u,ru,fun e => rx (e ▸ ru),uy⟩)
  · obtain ⟨u,hu,ux⟩ := pr
    by_cases ry : R y
    · exact ⟨x,w,y,px,qw,ry,wx.symm,xy,wy⟩
    have zx : z = x := by
      by_contra h
      exact alt ⟨z,rz,h,fun e => ry (e ▸ rz)⟩
    subst z
    rcases hu with pu | ru
    · by_cases uw : u = w
      · exact ⟨u,y,x,pu,qy,rz,uw.symm ▸ wy,ux,xy.symm⟩
      exact ⟨u,w,x,pu,qw,rz,uw,ux,wx⟩
    exact False.elim (alt ⟨u,ru,ux,fun e => ry (e ▸ ru)⟩)
  exact ⟨x,y,w,px,qy,rw,xy,wx.symm,wy.symm⟩

variable [DecidableEq α]

/-- M is a global maximum. N maximizes size then overlap with M while
    avoiding V. For each old member in V, one of its forbidden resources
    W has a unique old owner and avoiding W at full size forces R.
    I and J are a nonempty, two-way feasible component switch. -/
theorem batch_switch (ok : Finset α → Prop) (M N V R I J : Finset α)
    (cap : ∀ K, ok K → K.card ≤ M.card)
    (nv : Disjoint N V) (mr : Disjoint M R)
    (port : ∀ x ∈ M, x ∈ V → ∃ W : Finset α, x ∈ W ∧ W ⊆ V ∧
      (∀ y ∈ M, y ∈ W → x = y) ∧
      ∀ K, ok K → K.card = M.card → Disjoint K W → ¬ Disjoint K R)
    (lex : ∀ K, ok K → K.card = N.card → Disjoint K V →
      (K ∩ M).card ≤ (N ∩ M).card)
    (hi : I ⊆ M \ N) (hj : J ⊆ N \ M)
    (live : I.Nonempty ∨ J.Nonempty)
    (fwd : ok ((M \ I) ∪ J)) (rev : ok ((N \ J) ∪ I)) :
    J.card ≤ I.card ∧ (J.card = I.card →
      ¬ Disjoint I V ∧ ¬ Disjoint J R) := by
  have im : I ⊆ M := fun _ h => (mem_sdiff.mp (hi h)).1
  have jn : J ⊆ N := fun _ h => (mem_sdiff.mp (hj h)).1
  have df : Disjoint (M \ I) J := disjoint_left.mpr fun _ h g =>
    (mem_sdiff.mp (hj g)).2 (mem_sdiff.mp h).1
  have db : Disjoint (N \ J) I := disjoint_left.mpr fun _ h g =>
    (mem_sdiff.mp (hi g)).2 (mem_sdiff.mp h).1
  have sums := card_sdiff_add_card_eq_card im
  have sumt := card_sdiff_add_card_eq_card jn
  have uf := card_union_of_disjoint df
  have ub := card_union_of_disjoint db
  have cf := cap _ fwd
  refine ⟨by omega, ?_⟩
  intro same
  have eq := same.symm
  have iv : ¬ Disjoint I V := by
    intro h
    have av : Disjoint ((N \ J) ∪ I) V := by
      apply disjoint_left.mpr
      intro x hx
      rcases mem_union.mp hx with u | u
      · exact disjoint_left.mp nv (mem_sdiff.mp u).1
      · exact disjoint_left.mp h u
    have le := lex _ rev (by omega) av
    have sub : N ∩ M ⊆ ((N \ J) ∪ I) ∩ M := by
      intro x hx
      obtain ⟨n,m⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_union.mpr (.inl (mem_sdiff.mpr
        ⟨n,fun j => (mem_sdiff.mp (hj j)).2 m⟩)),m⟩
    have pos : 0 < I.card := by
      rcases live with a | b
      · exact card_pos.mpr a
      · exact eq.symm ▸ card_pos.mpr b
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have ss := (ssubset_iff_of_subset sub).mpr
      ⟨x, mem_inter.mpr ⟨mem_union.mpr (.inr hx),im hx⟩,
       fun g => (mem_sdiff.mp (hi hx)).2 (mem_inter.mp g).1⟩
    exact (Nat.not_lt_of_le le) (card_lt_card ss)
  refine ⟨iv,?_⟩
  rw [disjoint_left] at iv
  obtain ⟨x,hx,xv⟩ : ∃ x ∈ I, x ∈ V := by
    by_contra h
    exact iv (fun x i v => h ⟨x,i,v⟩)
  obtain ⟨W,_,sub,uniq,force⟩ := port x (im hx) xv
  intro jr
  have av : Disjoint ((M \ I) ∪ J) R := by
    apply disjoint_left.mpr
    intro y hy
    rcases mem_union.mp hy with u | u
    · exact disjoint_left.mp mr (mem_sdiff.mp u).1
    · exact disjoint_left.mp jr u
  have fw : Disjoint ((M \ I) ∪ J) W := by
    apply disjoint_left.mpr
    intro y hy yw
    rcases mem_union.mp hy with h | h
    · have e := uniq y (mem_sdiff.mp h).1 yw
      exact (mem_sdiff.mp h).2 (e ▸ hx)
    · exact disjoint_left.mp nv (jn h) (sub yw)
  exact force _ fwd (by omega) fw av

/-- Counting components with at most one zero-loss component. -/
theorem count_changes (n loss : ℕ) (d : Fin n → ℕ)
    (total : ∑ i, d i = loss) (zero : ∀ i j, d i = 0 → d j = 0 → i = j) :
    n ≤ loss + 1 := by
  classical
  let U := Finset.univ.filter fun i => d i ≠ 0
  have le : U.card ≤ loss := by
    rw [← total]
    calc
      U.card = ∑ _i ∈ U, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ U, d i := Finset.sum_le_sum fun i h =>
        Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp h).2
      _ ≤ ∑ i, d i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have small : (univ \ U).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    apply zero i j
    · by_contra h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i,h⟩)
    · by_contra h
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j,h⟩)
  have t := card_sdiff_add_card_eq_card (subset_univ U)
  rw [Finset.card_univ, Fintype.card_fin] at t
  omega

#print axioms rainbow
#print axioms batch_switch
#print axioms count_changes
end TuzaBoundary
