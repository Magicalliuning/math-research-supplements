import SmallUpper
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Counting the larger rows seeing at least m retained points

The coordinate differences remain independent after discarding every
other row. The cardinality bound therefore applies within each window.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q R A : Finset α} {m d k : ℕ}

def window (m : ℕ) (F : Finset (Finset α)) (Q : Finset α) :=
  (upper m F).filter fun A => m ≤ (Q ∩ A).card

def through (m : ℕ) (F : Finset (Finset α)) (R : Finset α) :=
  (upper m F).filter fun A => R ⊆ A

def charge (m : ℕ) (F : Finset (Finset α)) :=
  (upper m F).card + (upper (m+1) F).card

theorem TallCore.localize (h : TallCore m F Q) (hac : IsAC F) :
    TallCore m (window m F Q) Q := by
  refine ⟨h.1,?_⟩
  intro x hx
  obtain ⟨A,ha,B,hb,T,ht,hn,h1,h2⟩ := h.witness hx
  have hxa := (mem_inter.mp (h1.symm.subset (mem_insert_self _ _))).2
  have hxb : x ∉ B := fun hi => hn (h2.subset (mem_inter.mpr ⟨hx,hi⟩))
  have hta := ((subset_insert x T).trans h1.symm.subset).trans inter_subset_right
  have htb := h2.symm.subset.trans inter_subset_right
  have hlt := card_lt_card (show T ⊂ B from ⟨htb,fun hbt =>
    hxb ((hac B hb A ha (hbt.trans hta)).symm ▸ hxa)⟩)
  have hlarge : m < (Q ∩ A).card := by rw [h1,card_insert_of_notMem hn];omega
  have ha' : A ∈ window m F Q := mem_filter.mpr
    ⟨upper_iff.mpr ⟨ha,hlarge.trans_le (card_le_card inter_subset_right)⟩,hlarge.le⟩
  have hb' : B ∈ window m F Q := mem_filter.mpr
    ⟨upper_iff.mpr ⟨hb,ht.trans_lt hlt⟩,by rwa [h2]⟩
  exact ⟨T,mem_double.mpr ⟨hn,mem_image.mpr ⟨B,hb',h2⟩,mem_image.mpr ⟨A,ha',h1⟩⟩,ht⟩

theorem TallCore.window_count (h : TallCore m F Q) (hac : IsAC F) :
    Q.card+1 ≤ (window m F Q).card := by
  have hs : window m F Q ⊆ F := fun _ ha => (upper_iff.mp (mem_filter.mp ha).1).1
  exact ((h.localize hac).count (hac.subfamily hs)).trans (card_filter_le _ _)

theorem TallCore.incompatible (h : TallCore m F Q) (hac : IsAC F)
    (hc : R.card = 2) (hd : Disjoint R Q) :
    (through m F R).card + (Q.card+1) ≤ charge m F := by
  have hsub : through m F R ∪ window m F Q ⊆ upper m F :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hsmall : through m F R ∩ window m F Q ⊆ upper (m+1) F := by
    intro A ha
    obtain ⟨h1,h2⟩ := mem_inter.mp ha
    obtain ⟨hu,hra⟩ := mem_filter.mp h1
    have hh := (mem_filter.mp h2).2
    have hle := card_le_card (union_subset hra (inter_subset_right : Q ∩ A ⊆ A))
    rw [card_union_of_disjoint (disjoint_of_subset_right inter_subset_left hd),hc] at hle
    exact upper_iff.mpr ⟨(upper_iff.mp hu).1,by omega⟩
  have := h.window_count hac
  have := card_union_add_card_inter (through m F R) (window m F Q)
  have := card_le_card hsub
  have := card_le_card hsmall
  unfold charge
  omega

theorem two_windows (hc : charge m F ≤ 2*m+2) (hac : IsAC F)
    (hQ : TallCore m F Q) (hR : TallCore m F R) :
    m-1 ≤ (Q ∩ R).card := by
  have h1 := hQ.window_count hac
  have h2 := hR.window_count hac
  have h3 := hQ.large
  have h4 := hR.large
  have h5 := card_union_add_card_inter (window m F Q) (window m F R)
  have h6 := card_le_card (show window m F Q ∪ window m F R ⊆ upper m F from
    union_subset (filter_subset _ _) (filter_subset _ _))
  unfold charge at hc
  obtain ⟨B,hb⟩ := sdiff_nonempty.mpr (show ¬ window m F Q ∩ window m F R ⊆ upper (m+1) F
    from fun hs => by have := card_le_card hs;omega)
  obtain ⟨hb',hn⟩ := mem_sdiff.mp hb
  obtain ⟨hu,hqa⟩ := mem_filter.mp (mem_inter.mp hb').1
  have hra := (mem_filter.mp (mem_inter.mp hb').2).2
  have hbsize : B.card ≤ m+1 := le_of_not_gt fun h =>
    hn (upper_iff.mpr ⟨(upper_iff.mp hu).1,h⟩)
  have hab := card_le_card (show Q ∩ B ∪ R ∩ B ⊆ B from
    union_subset inter_subset_right inter_subset_right)
  have hc' := card_le_card (show (Q ∩ B) ∩ (R ∩ B) ⊆ Q ∩ R from
    inter_subset_inter inter_subset_left inter_subset_left)
  have := card_union_add_card_inter (Q ∩ B) (R ∩ B)
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.TallCore.window_count
#print axioms VCShadow.FieldProof.TallCore.incompatible
#print axioms VCShadow.FieldProof.two_windows
