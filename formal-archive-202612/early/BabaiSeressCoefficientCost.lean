import BabaiSeressIntegralLift
import BabaiSeressCyclicDiscrepancies
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Integral tuple-matrix coefficients and their total absolute size

The following lattice argument explains why total coefficient size enters
the question. It is a mathematical argument, separate from the Lean
declarations in this file.

Let `v(g)` be zero-one vectors of dimension `b ≥ 1`, with right
multiplication on the group represented by integral linear maps on these
vectors. Let `L(j)` be the integer span of the orbit vectors with word cost
at most `j`. By the rational span lemma, at radius `b` the rational span is
already the full rational orbit span `W`. If `r = dim W = 0` the assertion
is immediate. Otherwise choose `r` independent vectors from this ball and
`r` coordinate positions on which they form a nonsingular matrix `B`.
Projection to these coordinates is injective on `W`. In the projected
integer lattice the selected columns generate a sublattice of index
`|det B|` in `ℤ^r`. Thus in the saturation `W ∩ ℤ^b` the index of `L(b)`
is at most `|det B| ≤ r!`. The last inequality follows by expanding the
determinant of a zero-one matrix. Each subsequent strict inclusion at
least halves this index. A stationary step makes the lattice invariant
under all signed generators. Consequently all orbit vectors are integral
linear combinations of vectors at radius `b + ⌊log₂(r!)⌋`.

Apply this before the coordinate projection in
`BabaiSeressTupleDiscrepancies.projected_span`, with `b = n^(m+2*k)`.
The projection sends unmarked words to zero, and the remaining vectors to
the ordered-tuple discrepancy matrices. This gives integral coefficients
for arbitrary generators with polynomial word radius for fixed `m,k`.
It does not bound their total absolute size. The theorem
`coefficient_lower_bound` below concerns a prescribed cyclic sample.
-/

namespace BabaiSeressCoefficientCost

open Equiv Equiv.Perm Finset Function BabaiSeressConjugacyProfiles BabaiSeressTranslationLift
  BabaiSeressTupleDiscrepancies BabaiSeressCyclicDiscrepancies BabaiSeressDiameterTransfer
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Every point has a separating cyclic coordinate for actions by powers of
one permutation. Its modulus is the length of the particular cycle. -/
theorem cyclic_chart (g : Alt X) {l : ℕ} (r : Fin l → ℕ) (t : ℕ) (x : X) :
    ∃ p : ℕ, 0<p ∧ agreesAt (p := p) (fun i => g^(r i)) (g^t) x := by
  classical
  let p := minimalPeriod g.val x
  have pos : 0 < p := minimalPeriod_pos_of_mem_periodicPts (g.val.injective.mem_periodicPts x)
  let orbit (j : ℕ) := (g.val^j) x
  have reduced (j : ℕ) : orbit (j%p)=orbit j := by
    simpa only [orbit,p,Perm.coe_pow] using
      (iterate_mod_minimalPeriod_eq (f := g.val) (x := x) (n := j))
  have congruence (i j : ℕ) : orbit i=orbit j ↔ i%p=j%p := by
    rw [←reduced i,←reduced j]
    simpa only [orbit,Perm.coe_pow] using
      (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := g.val) (x := x) (Nat.mod_lt i pos) (Nat.mod_lt j pos))
  let U := univ.filter fun y => ∃ j, orbit j=y
  let f (y : X) : ZMod p := if h : ∃ j, orbit j=y then h.choose else 0
  have read (j : ℕ) : f (orbit j)=(j : ZMod p) := by
    let hit : ∃ i, orbit i=orbit j := ⟨j,rfl⟩
    simp only [f,dif_pos hit]
    exact (ZMod.natCast_eq_natCast_iff' ..).mpr ((congruence _ _).mp hit.choose_spec)
  have inside (j : ℕ) : orbit j∈U := mem_filter.mpr ⟨mem_univ _,j,rfl⟩
  have step (i j : ℕ) : (g^i).val (orbit j)=orbit (i+j) := by simp [orbit,pow_add,mul_apply]
  have chart : actsOn (fun i => g^(r i)) U f (fun i => (r i : ZMod p)) := by
    intro i y hy
    obtain ⟨j,rfl⟩ := (mem_filter.mp hy).2
    rw [step]
    exact ⟨inside _,by rw [read,read,Nat.cast_add,add_comm]⟩
  refine ⟨p,pos,U,inside 0,inside t,fun i y hy => (chart i y hy).1,?_⟩
  intro y hy diff
  obtain ⟨j,rfl⟩ := (mem_filter.mp hy).2
  refine ⟨f,_,chart,fun eq => diff ?_⟩
  change f (orbit j)=f (orbit t) at eq
  rw [read,read] at eq
  exact (congruence j t).mpr ((ZMod.natCast_eq_natCast_iff' ..).mp eq)

private theorem letters_of_short {G : Type*} [Group G] {S : Set G} {L : ℕ} {w : G}
    (wc : Short S L w) : ∃ l : List G, l.length≤L ∧ l.prod=w ∧ ∀ s∈l, s∈S ∨ s⁻¹∈S := by
  let Γ := BabaiSeressConjectures.cayleyGraph S
  have d : Γ.edist 1 w≤L := by simpa [Γ] using wc 1
  have path := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top L) d)
  obtain ⟨p,pl⟩ := path.exists_walk_length_eq_dist
  have spell {x y : G} (q : Γ.Walk x y) : ∃ l : List G,
      l.length=q.length ∧ l.prod=x⁻¹*y ∧ ∀ s∈l, s∈S ∨ s⁻¹∈S := by
    induction q with
    | nil => exact ⟨[],rfl,by simp,by simp⟩
    | @cons x y z edge tail ih =>
      obtain ⟨l,len,prod,letters⟩ := ih
      change (BabaiSeressConjectures.cayleyGraph S).Adj x y at edge
      rw [BabaiSeressConjectures.cayleyGraph,SimpleGraph.fromRel_adj] at edge
      refine ⟨(x⁻¹*y)::l,by simp [len],by simp [prod,mul_assoc],?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl|old
      · simpa using edge.2
      · exact letters s old
  obtain ⟨l,len,prod,letters⟩ := spell p
  rw [←path.coe_dist_eq_edist,←pl,←len] at d
  exact ⟨l,by exact_mod_cast d,by simpa using prod,letters⟩

/-- No fixed polynomial bounds the total absolute coefficient size of
integral single-point certificates in these families. -/
theorem coefficient_lower_bound (D N : ℕ) :
    ∃ n : ℕ, N≤n ∧ ∃ a : Alt (Fin n),
      (∃ c : Fin (Fintype.card (Fin 1 → Domain (Fin n))) → ℤ,
        (∑ i, c i • tupleGraph ℤ 1 (word (a^(3*i.val+1))))=tupleGraph ℤ 1 (word (1 : Alt (Fin n)))) ∧
      ∀ c : Fin (Fintype.card (Fin 1 → Domain (Fin n))) → ℤ,
        (∑ i, c i • tupleGraph ℤ 1 (word (a^(3*i.val+1))))=tupleGraph ℤ 1 (word (1 : Alt (Fin n))) →
        (5+3*n)^D<∑ i, (c i).natAbs := by
  classical
  obtain ⟨n,large,a,free,existsC,size,hard⟩ := polynomial_obstruction 1 D (max N 50)
  refine ⟨n,(le_max_left ..).trans large,a,existsC,?_⟩
  intro c eq
  let Y := Domain (Fin n)
  let I := Fin (Fintype.card (Fin 1 → Y))
  let P (i : I) := word (a^(3*i.val+1))
  let z := word (1 : Alt (Fin n))
  have cost (i : I) : Short (Set.range P) 1 (P i) := short_generator (Set.mem_range_self _)
  obtain ⟨w,wc,acts⟩ := BabaiSeressIntegralLift.integral_word P c z cost eq
  obtain ⟨t,target⟩ := target_power a free
  have same : w=z := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨p,pos,chart⟩ := cyclic_chart (word a) (fun i : I => 3*i.val+1) (3*t+1) x
    rw [target] at chart
    have ok : agreesAt (p := p) P z x := by simpa only [P,sampled] using chart
    have : NeZero p := ⟨pos.ne'⟩
    exact acts p x ok
  obtain ⟨l,len,prod,letters⟩ := letters_of_short wc
  rw [mul_one] at len
  by_contra! low
  have finalProd : l.prod=z := prod.trans same
  have nontriv : l.prod≠1 := by
    intro bad
    change z.val.support.card=3 at size
    rw [←finalProd,bad] at size
    simp at size
  have bound := hard l (len.trans low) (by
    intro b hb
    rcases letters b hb with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨i,i.isLt,Or.inl hi.symm⟩
    · exact ⟨i,i.isLt,Or.inr (by change b=(P i)⁻¹; rw [hi,inv_inv])⟩) nontriv
  change z.val.support.card=3 at size
  rw [finalProd,size] at bound
  omega

end BabaiSeressCoefficientCost

#print axioms BabaiSeressCoefficientCost.cyclic_chart
#print axioms BabaiSeressCoefficientCost.coefficient_lower_bound
