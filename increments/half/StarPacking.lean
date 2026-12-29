import StarFormula

/-! An edge can be used to pay for at most one failed neighborhood.
The remaining core may give an additional chromatic factor. -/
namespace OMA.S_half_connected_spanning_subgraphs.Stars
open SimpleGraph Finset Colors
open scoped Classical
variable {n k a s : ℕ} {G L : SimpleGraph (Fin n)} {S : Fans n k}

structure Packing (G L : SimpleGraph (Fin n)) (S : Fans n k) : Prop where
  sub : L ≤ G
  even : ∀ i, 2 ∣ (S i).card
  privateEdge : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → G.Adj x y ∧ ¬L.Adj x y
  linear : ∀ i j, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → x ∈ S j → y ∈ S j → i=j

def collision (p : Partition n) (t : Finset (Fin n)) : Prop :=
  ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ p.r x y

theorem budget_edges (h : Packing G L S) (p : Partition n) :
    internal L p + (univ.filter (fun i => collision p (S i))).card ≤ internal G p := by
  let I := {i : Fin k // collision p (S i)}
  have hh (i : I) : ∃ x ∈ S i.1, ∃ y ∈ S i.1, x ≠ y ∧ p.r x y := i.2
  choose x hx y hy hne hr using hh
  let U := (samePart G p).edgeSet
  let V := (samePart L p).edgeSet
  have hs : V ⊆ U := edgeSet_mono (show samePart L p ≤ samePart G p from
      fun _ _ e => ⟨h.sub e.1,e.2⟩)
  have he (i : I) : s(x i,y i) ∈ U \ V := by
    obtain ⟨hg,hl⟩ := h.privateEdge _ _ (hx i) _ (hy i) (hne i)
    exact ⟨(mem_edgeSet _).mpr ⟨hg,hr i⟩,fun e => hl ((mem_edgeSet _).mp e).1⟩
  let f : I → ↥(U \ V) := fun i => ⟨_,he i⟩
  have hf : Function.Injective f := by
    intro i j h0
    have eq : s(x i,y i)=s(x j,y j) := congrArg Subtype.val h0
    apply Subtype.ext
    apply h.linear _ _ _ (hx i) _ (hy i) (hne i)
    · rcases Sym2.eq_iff.mp eq with ⟨e,_⟩|⟨e,_⟩
      · rw [e];exact hx j
      rw [e];exact hy j
    rcases Sym2.eq_iff.mp eq with ⟨_,e⟩|⟨_,e⟩
    · rw [e];exact hy j
    rw [e];exact hx j
  have hi : (univ.filter (fun i => collision p (S i))).card ≤ (U \ V).ncard := by
    rw [← Nat.card_coe_set_eq]
    have hw := Nat.card_le_card_of_injective f hf
    unfold I at hw
    rwa [Nat.card_eq_fintype_card,Fintype.card_subtype] at hw
  change V.ncard + _ ≤ U.ncard
  have : (U \ V).ncard + V.ncard = U.ncard := Set.ncard_sdiff_add_ncard_of_subset hs
  omega

lemma factor_product {ι : Type} (t : Finset ι) (b : ι → ℕ) (w : ι → ℤ)
    (h : ∀ i ∈ t, (2:ℤ)^b i ∣ w i) :
    (2:ℤ)^(∑ i ∈ t, b i) ∣ ∏ i ∈ t, w i := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ h

theorem term_cost (G : SimpleGraph (Fin n)) (S : Fans n k) (p : Partition n) :
    (2:ℤ)^(cost (blocks p-1)+internal G p) ∣ term G S p := by
  rw [pow_add]
  apply dvd_mul_of_dvd_left
  exact mul_dvd_mul (dvd_mul_of_dvd_right (by exact_mod_cast cost_dvd (blocks p-1)) _) (dvd_refl _)

theorem packed_term (h : Packing G L S) (p : Partition n) :
    (2:ℤ)^(cost (blocks p-1)+internal L p+k) ∣ term G S p := by
  let b := fun i => if collision p (S i) then 0 else 1
  have hp : (2:ℤ)^(∑ i, b i) ∣ ∏ i, (weight p (S i) : ℤ) := by
    apply factor_product
    intro i _
    unfold b
    split
    · simp
    next hn =>
      rw [distinct p (S i) (fun x hx y hy e r => hn ⟨x,hx,y,hy,e,r⟩),pow_one]
      exact_mod_cast h.even i
  have ht : ∑ i, b i = (univ.filter (fun i => ¬collision p (S i))).card := by
    simp [b,sum_ite,filter_not]
  have hd := card_filter_add_card_filter_not (s:=univ) (fun i => collision p (S i))
  rw [card_univ,Fintype.card_fin] at hd
  have hi := budget_edges h p
  apply (pow_dvd_pow (2:ℤ)
    (show cost (blocks p-1)+internal L p+k ≤ cost (blocks p-1)+internal G p+∑ i, b i
      by omega)).trans
  rw [pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right
    (by exact_mod_cast cost_dvd (blocks p-1)) _) (dvd_refl _)) hp

theorem packing_div (r : Fin n) (h : Packing G L S) :
    2^k ∣ connectingCount (attach G S) := by
  suffices (2:ℤ)^k ∣ (connectingCount (attach G S):ℤ) by exact_mod_cast this
  rw [formula r]
  apply Finset.dvd_sum
  exact fun p _ => (pow_dvd_pow _ (Nat.le_add_left k _)).trans (packed_term h p)

theorem packing_chromatic (r : Fin n) (h : Packing G L S) (hs : 0 < s) (ha : a+1=2^s)
    (hc : AtLeast L (a+1)) :
    2^(cost a+k) ∣ connectingCount (attach G S) := by
  suffices (2:ℤ)^(cost a+k) ∣ (connectingCount (attach G S):ℤ) by exact_mod_cast this
  rw [formula r]
  apply Finset.dvd_sum
  intro p _
  have hp := pos_blocks p r
  have hb := budget hc p
  apply (pow_dvd_pow _ _).trans (packed_term h p)
  by_cases e : blocks p-1=a ∧ internal L p=0
  · rw [e.1,e.2,add_zero]
  have hw := first_weight (t:=blocks p-1) (e:=internal L p) hs ha (by omega) e
  omega

#print axioms budget_edges
#print axioms packed_term
#print axioms packing_div
#print axioms packing_chromatic
end OMA.S_half_connected_spanning_subgraphs.Stars
