import StableLabels
import LocalRules

/-! Every choice of one column from each triple of [I | A | I+A]
admits a common two-bit certificate if the connected count is prime to
three. The label assignment may depend on the choice of the columns. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Cuts
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {p : Rule n}

lemma elementary (hn : 2≤n) (hc : ¬3 ∣ connectingCount G)
    (hq : ∀ i, p i≠2) (hs : Stable G (active p)) : feasible G p := by
  obtain ⟨z,hz,hw⟩ := stable_labels hn hc hs
  refine ⟨z,fun i => ?_⟩
  have he : p i=0 ∨ p i=1 := by have := hq i;omega
  rcases he with he|he
  · rw [he];exact hz i
  rw [he]
  exact hw i (mem_active.mpr (by rw [he];decide))

lemma reduce (hn : 2≤n) (hc : ¬3 ∣ connectingCount G) (p : Rule n)
    (ih : ∀ (K : SimpleGraph (Fin n)) (q : Rule n),
      (active q).card < (active p).card → ¬3 ∣ connectingCount K → feasible K q) :
    feasible G p := by
  by_cases hp : ∃ i, p i=2
  · obtain ⟨i,hi⟩ := hp
    exact pull (ih (localAt G i) (alter G i p) (shrink G hi) (mt (local_iff hn G i).mp hc))
  push Not at hp
  by_cases hs : Stable G (active p)
  · exact elementary hn hc hp hs
  unfold Stable at hs
  push Not at hs
  obtain ⟨i,hi,j,hj,he⟩ := hs
  have hi1 : p i=1 := by
    have h := mem_active.mp hi
    have ht := hp i
    omega
  have hj1 : p j=1 := by
    have h := mem_active.mp hj
    have ht := hp j
    omega
  have h0 := shrink (localAt G i) (promote he hj1)
  rw [unchanged G hi1] at h0
  have hc' := mt (local_iff hn G i).mp hc
  have hc'' := mt (local_iff hn (localAt G i) j).mp hc'
  exact pull (pull (ih _ _ h0 hc''))

theorem transverse (hn : 2≤n) (hc : ¬3 ∣ connectingCount G) (p : Rule n) : feasible G p := by
  induction hm : (active p).card using Nat.strong_induction_on generalizing G p with
  | h m ih =>
    refine reduce hn hc p ?_
    intro K q hq hk
    exact ih _ (hq.trans_eq hm) hk q rfl

noncomputable def testSet (G : SimpleGraph (Fin n)) (p : Rule n) (i : Fin n) :=
  if p i=0 then {i} else if p i=1 then G.neighborFinset i else insert i (G.neighborFinset i)

lemma test_value (G : SimpleGraph (Fin n)) (p : Rule n) (z : Labels n) (i : Fin n) :
    combine z (testSet G p i) = select (p i) (z i) (fieldAt G z i) := by
  unfold testSet select
  split
  · simp [combine]
  split
  · rfl
  exact sum_insert (show i∉G.neighborFinset i by simp)

theorem all_choices (hn : 2≤n) (hc : ¬3 ∣ connectingCount G) (p : Rule n) :
    ∃ z : Labels n, ∀ i, (∑ j ∈ testSet G p i,z j) ≠0 := by
  obtain ⟨z,hz⟩ := transverse hn hc p
  refine ⟨z,fun i => ?_⟩
  change combine z (testSet G p i)≠0
  rw [test_value]
  exact hz i

theorem half_choices (hn : 2≤n) (hg : IsHalfConnected G) (p : Rule n) :
    ∃ z : Labels n, ∀ i, (∑ j ∈ testSet G p i,z j) ≠0 :=
  all_choices hn (half_nonzero hg) p

theorem open_neighborhoods (hn : 2≤n) (hg : IsHalfConnected G) :
    ∃ z : Labels n, ∀ i, (∑ j ∈ G.neighborFinset i,z j) ≠0 := by
  simpa [testSet] using half_choices hn hg (fun _ => 1)

#print axioms transverse
#print axioms all_choices
#print axioms half_choices
#print axioms open_neighborhoods
end OMA.S_half_connected_spanning_subgraphs.Phase
