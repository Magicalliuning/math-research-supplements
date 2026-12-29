import ConnectedCore

/-! Given a vertex set X, extend its complement to a dominating set.
The cost inside X is governed by low degrees there. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset Cuts Retain
open scoped Classical
variable {n L : ℕ} {F : SimpleGraph (Fin n)} {X S U : Finset (Fin n)}

def Dominates (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  ∀ v ∈ X, ∃ w ∉ X, F.Adj v w

noncomputable def alone (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  X.filter (fun v => ∀ w, F.Adj v w → w ∈ X)

noncomputable def low (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) (d : ℕ) :=
  X.filter (fun v => F.degree v < d)

lemma lost (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) (v : Fin n) :
    (alone F (X.erase v)).card + (neighbors F (alone F X) v).card ≤ (alone F X).card := by
  have hs : alone F (X.erase v) ⊆ alone F X := by
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_erase.mp hx').2,fun y hy => (mem_erase.mp (he _ hy)).2⟩
  have hd : Disjoint (alone F (X.erase v)) (neighbors F (alone F X) v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hv
    exact notMem_erase v X ((mem_filter.mp hx).2 v (mem_filter.mp hv).2.symm)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset hs (filter_subset _ _))

theorem greedy (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) (L : ℕ) :
    ∃ S ⊆ X, L*(X \ S).card + (alone F S).card ≤ (alone F X).card ∧
      ∀ v ∈ S, (neighbors F (alone F S) v).card < L := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : ∀ v ∈ X, (neighbors F (alone F X) v).card < L
    · exact ⟨X,Subset.refl _,by simp,h⟩
    push Not at h
    obtain ⟨v,hv,ht⟩ := h
    obtain ⟨S,hs,he,hm⟩ := ih _ (erase_ssubset hv)
    have hS := hs.trans (erase_subset _ _)
    have ha := card_erase_add_one hv
    have hb := card_sdiff_add_card_eq_card hs
    have hc := card_sdiff_add_card_eq_card hS
    have hd : (X \ S).card=(X.erase v \ S).card+1 := by omega
    have hu := lost F X v
    exact ⟨S,hS,by rw [hd,Nat.mul_succ];omega,hm⟩

lemma alone_degree (F : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (x : Fin n) (hx : x ∈ alone F S) : (neighbors F S x).card = F.degree x := by
  have he : neighbors F S x = F.neighborFinset x := by
    ext y
    rw [mem_neighborFinset]
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp hx).2 _ h,h⟩⟩
  rw [he,card_neighborFinset_eq_degree]

lemma alone_count (hL : 0<L) (h : ∀ v ∈ S, (neighbors F (alone F S) v).card < L) :
    L*(alone F S).card ≤ S.card + L*(low F S (L*L)).card := by
  let V := (alone F S).filter fun x => L*L ≤ F.degree x
  have h1 : V.card * (L*L) ≤ between F V S := by
    apply card_nsmul_le_sum
    intro x hx
    rw [alone_degree _ _ _ (mem_filter.mp hx).1]
    exact (mem_filter.mp hx).2
  have h2 : between F V S ≤ S.card * L := by
    rw [Cuts.flip]
    apply sum_le_card_nsmul
    intro v hv
    refine (card_le_card ?_).trans (h v hv).le
    exact fun x he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
  have h3 : L*V.card ≤ S.card := by
    have hh := h1.trans h2
    rw [← mul_assoc,mul_comm V.card L] at hh
    exact Nat.le_of_mul_le_mul_right hh hL
  have h4 : alone F S ⊆ V ∪ low F S (L*L) := by
    intro x hx
    rcases le_or_gt (L*L) (F.degree x) with hh|hh
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,hh⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨(mem_filter.mp hx).1,hh⟩))
  apply (Nat.mul_le_mul_left L ((card_le_card h4).trans (card_union_le _ _))).trans
  rw [mul_add]
  exact Nat.add_le_add_right h3 _

theorem dominate (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) (hL : 0<L) :
    ∃ R ⊆ X, Dominates F R ∧
      L*(X \ R).card ≤ 2*X.card + L*(low F X (L*L)).card := by
  obtain ⟨S,hS,he,ht⟩ := greedy F X L
  let R := S \ alone F S
  have hr : R ⊆ X := sdiff_subset.trans hS
  refine ⟨R,hr,?_,?_⟩
  · intro v hv
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hv
    have ha : ¬∀ w, F.Adj v w → w∈S := fun hh => hn (mem_filter.mpr ⟨hs,hh⟩)
    push Not at ha
    obtain ⟨w,hw,hh⟩ := ha
    exact ⟨w,fun he => hh (mem_sdiff.mp he).1,hw⟩
  have h1 : (alone F X).card ≤ X.card := card_le_card (filter_subset _ _)
  have h2 := alone_count hL ht
  have h3 : low F S (L*L) ⊆ low F X (L*L) :=
    fun _ hh => mem_filter.mpr ⟨hS (mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
  have h4 := Nat.mul_le_mul_left L (card_le_card h3)
  have h5 := card_le_card hS
  have h6 := card_sdiff_add_card_eq_card hr
  have h7 := card_sdiff_add_card_eq_card hS
  have h8 : R.card+(alone F S).card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [show (X \ R).card=(X \ S).card+(alone F S).card by omega,mul_add]
  omega

#print axioms greedy
#print axioms alone_count
#print axioms dominate
end OMA.S_half_connected_spanning_subgraphs.Dom
