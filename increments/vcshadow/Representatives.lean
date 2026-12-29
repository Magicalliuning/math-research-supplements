import Fence

/-!
# An extra independent row on the actual shadow

A representative of each tested member is the unique subface avoiding its
transversal. Two representatives are used for one untested large member.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F U H J : Finset (Finset α)}
  {A B X Y Z W : Finset α} {d : ℕ}

theorem Tests.exclude (t : Tests d F U) (C : U) (hc : C.val ∈ F)
    (hx : X ⊆ C.val) (hpass : ∀ R ∈ J, R = X ∨ Pass d (t.E C) (t.P C) R)
    [Fintype α] (ha : Active d H) (hh : H ⊆ J) (hr : ∀ R ∈ H, R.card = d+1) :
    X ∉ H := by
  intro hX
  have hd := (t.block C).2.1
  apply ha.no_unique hr (t.block C).1 _ hX (disjoint_of_subset_right hx hd)
  · intro R hR hdis
    rcases hpass R (hh hR) with rfl | hp
    · rfl
    · exact (hp.1.ne_empty (disjoint_iff_inter_eq_empty.mp hdis)).elim
  · intro he hs
    have hm := t.missing C he
    obtain ⟨R,hR,heq⟩ := hs hm.sub
    rcases hpass R (hh hR) with rfl | hp
    · exact hm.absent _ hc ((disjoint_iff_inter_eq_empty.mp hd).trans
        ((disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_right hx hd)).symm.trans heq))
    · exact hp.2 he heq

theorem no_pair_shatter (hvc : F.vcDim ≤ d) (hb : B ∈ F)
    (hy : Y ⊆ B) (hc : Y.card = d+1) (hmatch : ∃ A ∈ F, Y ∩ A = Y ∩ Z)
    (hh : ∀ R ∈ H, R ∈ F ∨ R = Y ∨ R = Z) (hsh : H.Shatters Y) : False := by
  have hs : F.Shatters Y := by
    intro P hp
    obtain ⟨R,hr,rfl⟩ := hsh hp
    rcases hh R hr with hf | rfl | rfl
    · exact ⟨R,hf,rfl⟩
    · exact ⟨B,hb,(inter_eq_left.mpr hy).trans (inter_self _).symm⟩
    · exact hmatch
  have := hs.card_le_vcDim.trans hvc
  omega

theorem pair_injective [Fintype α] (hvc : F.vcDim ≤ d) (hb : B ∈ F)
    (hy : Y ⊆ B) (hz : Z ⊆ B)
    (hmatch : ∃ A ∈ F, Y ∩ A = Y ∩ Z ∧ Z ∩ A = Z ∩ Y)
    (hr : ∀ R ∈ J, R.card = d+1)
    (htrim : ∀ H ⊆ J, Active d H → ∀ R ∈ H, R ∈ F ∨ R = Y ∨ R = Z) :
    Function.Injective (incidence d J) := by
  by_contra hn
  obtain ⟨H,hh,h⟩ := active_subset hn
  have hp := htrim H hh h
  have hsh {R : Finset α} (hR : R ∈ H) : H.Shatters R := h.all_traces (fun T hT => hr T (hh hT)) hR
  obtain ⟨A,ha,hyA,hzA⟩ := hmatch
  have hsub : H ⊆ F := by
    intro R hR
    rcases hp R hR with hf | he | he
    · exact hf
    · subst R
      exact (no_pair_shatter hvc hb hy (hr _ (hh hR)) ⟨A,ha,hyA⟩ hp (hsh hR)).elim
    · subst R
      exact (no_pair_shatter hvc hb hz (hr _ (hh hR)) ⟨A,ha,hzA⟩
        (fun X hx => (hp X hx).imp_right Or.symm) (hsh hR)).elim
  obtain ⟨R,hR⟩ := h.1
  have hle := ((hsh hR).mono_left hsub).card_le_vcDim.trans hvc
  rw [hr R (hh hR)] at hle
  omega

def exceptions (d : ℕ) (F : Finset (Finset α)) (B : Finset α) :=
  F.filter fun A => d+1 < A.card ∧ A ≠ B

theorem Tests.another (t : Tests d F (exceptions d F B)) (hd : 1 ≤ d)
    (ht : Tight d F) (hl : Large d F) (hac : IsAC F)
    (hb : B ∈ F)
    (hw : W ⊆ B) (hc : W.card = d) (hg : t.good B W) :
    ∃ A ∈ F, B ∩ A = W := by
  have hs : W ∈ shadow d (F.erase B) := by
    rw [ht.erase_shadow hd hl hb]
    exact mem_shadow.mpr ⟨hc,B,hb,hw⟩
  obtain ⟨_,A,ha,hwa⟩ := mem_shadow.mp hs
  obtain ⟨hne,haf⟩ := mem_erase.mp ha
  have hle : A.card ≤ d+1 := by
    by_contra! hn
    let C : exceptions d F B := ⟨A,mem_filter.mpr ⟨haf,hn,hne⟩⟩
    obtain ⟨x,hx⟩ := (hg C hne.symm).1
    exact disjoint_left.mp (t.block C).2.1 (mem_inter.mp hx).1 (hwa (mem_inter.mp hx).2)
  refine ⟨A,haf,eq_of_subset_of_card_le (subset_inter hw hwa) ?_ |>.symm⟩
  have hlt : B ∩ A ⊂ A := by
    refine ⟨inter_subset_right,fun hs' => ?_⟩
    exact hne (hac _ haf _ hb (hs'.trans inter_subset_left))
  have := card_lt_card hlt
  omega

theorem two_faces (hw : W ⊆ B) (hc : W.card = d) (hb : d+1 < B.card) :
    ∃ Y Z : Finset α, W ⊆ Y ∧ Y ⊆ B ∧ Y.card = d+1 ∧ W ⊆ Z ∧ Z ⊆ B ∧
      Z.card = d+1 ∧ Y ≠ Z ∧ Y ∩ Z = W := by
  obtain ⟨Y,hwy,hyb,hy⟩ := exists_subsuperset_card_eq hw
    (by omega : W.card ≤ d+1) hb.le
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ Y from fun h => by
    have := card_le_card h; omega)
  obtain ⟨hxb,hxn⟩ := mem_sdiff.mp hx
  have hny : x ∉ W := fun h => hxn (hwy h)
  refine ⟨Y,insert x W,hwy,hyb,hy,subset_insert _ _,insert_subset_iff.mpr ⟨hxb,hw⟩,
    by rw [card_insert_of_notMem hny,hc],
    fun he => hxn (he.symm ▸ mem_insert_self _ _),?_⟩
  ext i
  have h1 : i ∈ W → i ∈ Y := fun h => hwy h
  have h2 : i = x → i ∉ Y := by rintro rfl; exact hxn
  simp only [mem_inter,mem_insert]
  tauto

end VCShadow
