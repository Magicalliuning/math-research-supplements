import SwapRigidity

/-!
# A single star of exact exchanges forces a complete layer

We only assume exact exchanges at one used point x. The local
arguments from SwapClosure and SwapRigidity are repeated here with
this weaker quantifier. A member of the candidate layer can always
be lifted by exchanging x with a second point.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k : ℕ} {x y z w : α}

def ExactAt (k : ℕ) (F : Finset (Finset α)) (x : α) : Prop :=
  ∀ y, y ∈ nbr x F → ExactSwap k F x y

theorem ExactAt.back (h : ExactAt k F x) (hk : 1 ≤ k) (hac : IsAC F)
    (hl : Large (k+1) F) (hy : y ∈ nbr x F)
    (hw : w ∈ usedPoints (twins x y F)) : w ∈ pairSupport F x y := by
  obtain ⟨hne,A,ha,hxa,hya⟩ := mem_nbr.mp hy
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,y} from fun hs => by
    have := (hl _ ha).trans ((card_le_card hs).trans card_le_two)
    omega)
  obtain ⟨hza,hzn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hzn
  by_cases he : w = z
  · exact in_pair.mpr ⟨A,ha,hxa,hya,he.symm ▸ hza⟩
  have hxw : w ≠ x := by
    obtain ⟨B,hb,hwb⟩ := mem_used.mp hw
    exact fun hh => (twins_lift hac hb).1 (hh ▸ hwb)
  have hxz := h z (mem_nbr.mpr ⟨hzn.1,A,ha,hxa,hza⟩)
  have hz' := (h y hy).in_support hk hl (in_pair.mpr ⟨A,ha,hxa,hya,hza⟩) hzn.1 hzn.2
  have hw' := hxz.in_support hk hl (in_pair.mpr ((h y hy).joint hk hac hz' hw)) hxw he
  have hy' := hxz.in_support hk hl (in_pair.mpr ⟨A,ha,hxa,hza,hya⟩) hne (Ne.symm hzn.2)
  exact in_pair.mpr (hxz.joint hk hac hy' hw')

theorem ExactAt.pair_subset (h : ExactAt k F x) (hk : 1 ≤ k) (hac : IsAC F)
    (hl : Large (k+1) F) (hy : y ∈ nbr x F)
    (hz : z ∈ pairSupport F x y) (hn : z ≠ x) :
    pairSupport F x y ⊆ pairSupport F x z := by
  by_cases hzy : z = y
  · subst z;exact Subset.rfl
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  intro w hw
  by_cases hwx : w = x
  · subst w;exact in_pair.mpr ⟨A,ha,hxa,hza,hxa⟩
  by_cases hwy : w = y
  · subst w;exact in_pair.mpr ⟨A,ha,hxa,hza,hya⟩
  have e := h y hy
  exact in_pair.mpr (e.joint hk hac (e.in_support hk hl hz hn hzy)
    (e.in_support hk hl hw hwx hwy))

theorem ExactAt.turn (h : ExactAt k F x) (hk : 1 ≤ k) (hac : IsAC F)
    (hl : Large (k+1) F) (hy : y ∈ nbr x F)
    (hz : z ∈ pairSupport F x y) (hn : z ≠ x) :
    z ∈ nbr x F ∧ pairSupport F x z = pairSupport F x y := by
  obtain ⟨A,ha,hxa,hya,hza⟩ := in_pair.mp hz
  have hz' := mem_nbr.mpr ⟨hn,A,ha,hxa,hza⟩
  exact ⟨hz',Subset.antisymm (h.pair_subset hk hac hl hz'
    (in_pair.mpr ⟨A,ha,hxa,hza,hya⟩) (mem_nbr.mp hy).1)
    (h.pair_subset hk hac hl hy hz hn)⟩

theorem ExactAt.layer_at (h : ExactAt k F x) (hk : 1 ≤ k)
    (hac : IsAC F) (hl : Large (k+1) F) (hy : y ∈ nbr x F) :
    ∃ s : ℕ, k < s ∧ (pairSupport F x y).card = s+k+2 ∧
      twins x y F = (((pairSupport F x y).erase x).erase y).powersetCard s := by
  obtain ⟨s,Q,hs,hq,he⟩ := (h y hy).full
  have hQ : Q = usedPoints (twins x y F) := by
    refine Subset.antisymm ?_ ?_
    · intro i hi
      obtain ⟨A,hA,hAQ,hAc⟩ := exists_subsuperset_card_eq (n := s) (singleton_subset_iff.mpr hi)
        (by rw [card_singleton]; omega) (by omega)
      exact mem_used.mpr ⟨A,he.symm ▸ mem_powersetCard.mpr ⟨hAQ,hAc⟩,
        singleton_subset_iff.mp hA⟩
    · intro i hi
      obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
      rw [he] at ha
      exact (mem_powersetCard.mp ha).1 hiA
  have hsup : ((pairSupport F x y).erase x).erase y = Q := by
    rw [hQ]
    refine Subset.antisymm ?_ ?_
    · intro i hi
      obtain ⟨hiy,hh⟩ := mem_erase.mp hi
      obtain ⟨hix,hm⟩ := mem_erase.mp hh
      exact (h y hy).in_support hk hl hm hix hiy
    · intro i hi
      obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
      obtain ⟨hx',hy',_,_⟩ := twins_lift hac ha
      exact mem_erase.mpr ⟨fun h => hy' (h ▸ hiA),mem_erase.mpr
        ⟨fun h => hx' (h ▸ hiA),h.back hk hac hl hy hi⟩⟩
  obtain ⟨hn,B,hb,hxb,hyb⟩ := mem_nbr.mp hy
  have hx' : x ∈ pairSupport F x y := in_pair.mpr ⟨B,hb,hxb,hyb,hxb⟩
  have hy' : y ∈ (pairSupport F x y).erase x :=
    mem_erase.mpr ⟨hn,in_pair.mpr ⟨B,hb,hxb,hyb,hyb⟩⟩
  have h1 := card_erase_add_one hx'
  have h2 := card_erase_add_one hy'
  rw [hsup] at h2
  exact ⟨s,hs,by omega,by rw [hsup,he]⟩


theorem ExactAt.layer (h : ExactAt k F x) (hk : 1 ≤ k) (hx : x ∈ usedPoints F)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) : Layer (k+1) F := by
  obtain ⟨A,ha,hxa⟩ := mem_used.mp hx
  have hc := hl A ha
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.erase x).card by
    rw [card_erase_of_mem hxa];omega)
  obtain ⟨hn,hya⟩ := mem_erase.mp hy
  have he : y ∈ nbr x F := mem_nbr.mpr ⟨hn,A,ha,hxa,hya⟩
  let Q := pairSupport F x y
  obtain ⟨s,hs,hq,_⟩ := h.layer_at hk hac hl he
  change Q.card = s+k+2 at hq
  have hmove (z : α) (hz : z ∈ Q) (hzx : z ≠ x) :
      twins x z F = ((Q.erase x).erase z).powersetCard s := by
    obtain ⟨hz',heq⟩ := h.turn hk hac hl he hz hzx
    obtain ⟨t,_,ht,hf⟩ := h.layer_at hk hac hl hz'
    change pairSupport F x z = Q at heq
    rw [heq] at ht hf
    rwa [show s = t by omega]
  have hfull : Q.powersetCard (s+1) ⊆ F := by
    intro R hr
    obtain ⟨hrq,hrc⟩ := mem_powersetCard.mp hr
    by_cases hxr : x ∈ R
    · obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ Q ⊆ R from
        fun hh => by have := card_le_card hh;omega)
      obtain ⟨hzq,hzr⟩ := mem_sdiff.mp hz
      have hzx : z ≠ x := fun hh => hzr (hh.symm ▸ hxr)
      have ht : R.erase x ∈ twins x z F := by
        rw [hmove z hzq hzx,mem_powersetCard]
        exact ⟨subset_erase.mpr ⟨erase_subset_erase _ hrq,fun hh => hzr (mem_erase.mp hh).2⟩,
          by rw [card_erase_of_mem hxr];omega⟩
      have hh := (twins_lift hac ht).2.2.1
      rwa [insert_erase hxr] at hh
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
    have hzx : z ≠ x := fun hh => hxr (hh ▸ hz)
    have ht : R.erase z ∈ twins x z F := by
      rw [hmove z (hrq hz) hzx,mem_powersetCard]
      exact ⟨erase_subset_erase _ (subset_erase.mpr ⟨hrq,hxr⟩),
        by rw [card_erase_of_mem hz];omega⟩
    have hh := (twins_lift hac ht).2.2.2
    rwa [insert_erase hz] at hh
  exact ⟨s+1,Q,by omega,by omega,eq_of_layer_subset hac hv (by omega) (by omega) hfull⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.ExactAt.layer
