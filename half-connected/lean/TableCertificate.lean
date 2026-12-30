import RootRecurrence

/-!
Soundness of a finite integer certificate. For each vertex set containing
the chosen root, test the component identity. The test uses finite vertex
sets, input edges and natural numbers only.
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.S_half_connected_spanning_subgraphs.RootDP

variable {n : ℕ} {r : Fin n} {G : SimpleGraph (Fin n)}

lemma inside_empty (G : SimpleGraph (Fin n)) : inside G ∅ = ⊥ := by
  apply bot_unique
  intro i j h
  exact False.elim ((Finset.notMem_empty _) h.2.1)

theorem solve (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hr : r ∈ S) :
    count G r S = 2 ^ (inside G S).edgeSet.ncard -
      ∑ T ∈ (subs S r).erase S, count G r T * 2 ^ (inside G (S \ T)).edgeSet.ncard := by
  have hm : S ∈ subs S r := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hr⟩
  have h := recurrence G hr
  rw [← Finset.add_sum_erase _ _ hm, show S \ S = ∅ by ext; simp, inside_empty, edgeSet_bot,
    Set.ncard_empty, pow_zero, mul_one] at h
  exact (Nat.sub_eq_of_eq_add h).symm

def check (r : Fin n) (e f : Finset (Fin n) → ℕ) : Prop :=
  ∀ S ∈ subs univ r, f S =
    2 ^ e S - ∑ T ∈ (subs S r).erase S, f T * 2 ^ e (S \ T)

theorem valid {e f : Finset (Fin n) → ℕ}
    (he : ∀ S, e S = (inside G S).edgeSet.ncard) (hc : check r e f) :
    ∀ S : Finset (Fin n), r ∈ S → f S = count G r S := by
  intro S
  refine Finset.strongInductionOn S ?_
  intro U ih hu
  have h := hc U (mem_filter.mpr ⟨mem_powerset.mpr (Finset.subset_univ _), hu⟩)
  rw [h, solve G hu, he]
  congr 1
  apply Finset.sum_congr rfl
  intro T ht
  obtain ⟨hne, hm⟩ := mem_erase.mp ht
  obtain ⟨hsub, hr⟩ := mem_filter.mp hm
  have hss : T ⊂ U := (mem_powerset.mp hsub).ssubset_of_ne hne
  rw [ih T hss hr, he]

def listed (L : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i,j) ∈ L

def edgeList (L : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (L.filter fun e => e.1 ≠ e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S).image fun e => s(e.1,e.2)

theorem edgeList_correct (L : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    (edgeList L S).card = (inside (listed L) S).edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  apply Set.ext
  intro e
  refine Sym2.inductionOn e ?_
  intro i j
  change s(i,j) ∈ edgeList L S ↔
    (i ≠ j ∧ ((i,j) ∈ L ∨ (j,i) ∈ L)) ∧ i ∈ S ∧ j ∈ S
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hm, he⟩ := Finset.mem_image.mp h
    obtain ⟨hl, hn, ha, hb⟩ := Finset.mem_filter.mp hm
    change s(a,b) = s(i,j) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨hn, Or.inl hl⟩, ha, hb⟩
    · exact ⟨⟨Ne.symm hn, Or.inr hl⟩, hb, ha⟩
  · rintro ⟨⟨hn, h | h⟩, hi, hj⟩
    · exact Finset.mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨h, hn, hi, hj⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(j,i), mem_filter.mpr ⟨h, hn.symm, hj, hi⟩, Sym2.eq_swap⟩

def accept (L : Finset (Fin n × Fin n)) (r : Fin n) (f : Finset (Fin n) → ℕ) : Prop :=
  check r (fun S => (edgeList L S).card) f ∧ 2 * f univ = 2 ^ (edgeList L univ).card

theorem sound {L : Finset (Fin n × Fin n)} {f : Finset (Fin n) → ℕ}
    (hc : accept L r f) : IsHalfConnected (listed L) := by
  have h := valid (edgeList_correct L) hc.1 univ (mem_univ r)
  have ht := hc.2
  rw [h, count_full, edgeList_correct, inside_full] at ht
  exact ht

theorem complete (L : Finset (Fin n × Fin n)) (r : Fin n) (hg : IsHalfConnected (listed L)) :
    ∃ f : Finset (Fin n) → ℕ, accept L r f := by
  refine ⟨count (listed L) r, ?_, ?_⟩
  · intro S hS
    have hr : r ∈ S := (mem_filter.mp hS).2
    simp_rw [edgeList_correct]
    exact solve _ hr
  · rw [count_full, edgeList_correct, inside_full]
    exact hg

#print axioms solve
#print axioms sound
#print axioms complete

end OMA.S_half_connected_spanning_subgraphs.RootDP
