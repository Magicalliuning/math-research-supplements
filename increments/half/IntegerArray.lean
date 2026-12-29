import NeighborhoodBag

/-! An integer formula using a finite set of off-diagonal unordered
pairs and all maps from the old indices to n labels. No quotient
enumeration is needed in the final test. -/
namespace OMA.S_half_connected_spanning_subgraphs.Arrays
open SimpleGraph Finset Stars Colors Bags
open scoped Classical
variable {n k : ℕ}

abbrev Pairs (n : ℕ) := Finset (Sym2 (Fin n))

def loopless (E : Pairs n) := ∀ e ∈ E, ¬e.IsDiag

def length (c : Fin n → Fin n) := (univ.image c).card

def equalPairs (E : Pairs n) (c : Fin n → Fin n) :=
  (E.filter (fun e => (e.map c).IsDiag)).card

def load (c : Fin n → Fin n) (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, (2:ℕ)^(S.filter (fun y => y < x ∧ c y=c x)).card

def test (E : Pairs n) (u : Bag n) : ℤ :=
  ∑ c : Fin n → Fin n, ((n-length c).factorial:ℤ) *
    ((-1:ℤ)^(length c-1) * (length c-1).factorial * 2^equalPairs E c *
      ∏ S, (load c S:ℤ)^u S)

lemma length_eq (c : Fin n → Fin n) : blocks (Setoid.ker c)=length c := by
  let p := Setoid.ker c
  let R := univ.image c
  let g : Fin n → R := fun i => ⟨c i,mem_image_of_mem _ (mem_univ i)⟩
  let f : Quotient p → R := Quotient.lift g (fun _ _ e => Subtype.ext e)
  have hi : Function.Bijective f := by
    constructor
    · intro x y he
      obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
      obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
      exact Quotient.sound (show c i=c j from congrArg (fun u : R => u.val) he)
    rintro ⟨x,hx⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨Quotient.mk p i,Subtype.ext rfl⟩
  unfold blocks
  rw [Nat.card_congr (Equiv.ofBijective f hi),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

lemma group_all (f : Partition n → ℤ) :
    (∑ c : Fin n → Fin n, ((n-blocks (Setoid.ker c)).factorial:ℤ) * f (Setoid.ker c)) =
      (n.factorial:ℤ) * ∑ p, f p := by
  rw [← Finset.sum_fiberwise univ (fun c : Fin n → Fin n => Setoid.ker c),mul_sum]
  apply sum_congr rfl
  intro p _
  have hb : blocks p ≤ n := by
    unfold blocks
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_quotient_le p
  have he (c : Fin n → Fin n) (hc : c ∈ univ.filter (fun c => Setoid.ker c=p)) :
      ((n-blocks (Setoid.ker c)).factorial:ℤ) * f (Setoid.ker c) =
      ((n-blocks p).factorial:ℤ) * f p := by rw [(mem_filter.mp hc).2]
  have hh := partition_count p n
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred] at hh
  rw [sum_congr rfl he, sum_const,nsmul_eq_mul,hh,← mul_assoc,mul_comm (↑(n.descFactorial (blocks p)) : ℤ),
    ← Nat.cast_mul,Nat.factorial_mul_descFactorial hb]

lemma equal_pairs (G : SimpleGraph (Fin n)) (E : Pairs n) (h : G.edgeSet = (E : Set (Sym2 (Fin n))))
    (c : Fin n → Fin n) : internal G (Setoid.ker c) = equalPairs E c := by
  have he : (samePart G (Setoid.ker c)).edgeSet =
      ↑(E.filter (fun e => (e.map c).IsDiag)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edgeSet,mem_coe,mem_filter,Sym2.map_mk,Sym2.mk_isDiag_iff,← mem_coe,← h,mem_edgeSet]
      rfl
  unfold internal equalPairs
  rw [he,Set.ncard_coe_finset]

theorem test_eq (G : SimpleGraph (Fin n)) (E : Pairs n) (h : G.edgeSet = (E : Set (Sym2 (Fin n))))
    (u : Bag n) : test E u = (n.factorial:ℤ) * score G u := by
  unfold score test
  rw [← group_all]
  apply sum_congr rfl
  intro c _
  have hl (S) : load c S = weight (Setoid.ker c) S := by
    unfold load weight
    apply sum_congr rfl
    intro x _
    apply congrArg (fun V : Finset (Fin n) => (2:ℕ)^V.card)
    ext y
    simp only [mem_filter,Setoid.ker_def]
  rw [length_eq,equal_pairs G E h]
  simp only [hl]

def oldGraph (E : Pairs n) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

theorem actual {E : Pairs n} (h : loopless E) : (oldGraph E).edgeSet=(E : Set (Sym2 (Fin n))) := by
  unfold oldGraph
  rw [edgeSet_fromEdgeSet]
  exact Set.ext fun e => ⟨fun h => h.1,fun he => ⟨he,h e he⟩⟩

theorem factory (o : Fin n) (E : Pairs n) (h : loopless E) (u : Bag n)
    (hu : count u=k) :
    ∃ G : SimpleGraph (Fin (n+k)), G.edgeSet.ncard = E.card + edges u ∧
      (n.factorial:ℤ)*connectingCount G = test E u := by
  obtain ⟨T,rfl⟩ := realize u hu
  refine ⟨Stars.attach (oldGraph E) T,?_,?_⟩
  · rw [size_value,actual h,Set.ncard_coe_finset]
  rw [test_eq _ E (actual h),count_value o]

#print axioms length_eq
#print axioms group_all
#print axioms test_eq
#print axioms actual
#print axioms factory
end OMA.S_half_connected_spanning_subgraphs.Arrays
