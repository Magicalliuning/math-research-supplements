import TradeCube
import ResonantBound

/-!
# A trade on a facet of a given face

One of the moving coordinates is prescribed in the nonempty set B.
It is paired with the omitted vertex j. The remaining r pairs give a
vector killed by the down map. The enlarged set P can depend on B.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {r d : ℕ} {B T Y : Finset α} {j : α}

theorem facet_trade (K : Type*) [Field K] (hT : T.card = d)
    (hj : j ∉ T) (hb : B ⊆ T) (hne : B.Nonempty) (hr : r < d)
    (hy : Y.card = r) (hd : Disjoint (insert j T) Y) (hh : InHull F (insert j T ∪ Y)) :
    ∃ P, B ⊆ P ∧ P ⊆ T ∧ r < P.card ∧ ∃ v : shadow d F → K,
      down K d r F v = 0 ∧ moment v T = 1 ∧
      (∀ S, moment v S ≠ 0 → S ⊆ insert j T ∪ Y) ∧
      (∀ S, B ⊆ S → S ⊆ insert j T → moment v S ≠ 0 → P ⊆ S ∧ S ⊆ T) ∧
      (∀ S, P ⊆ S → moment v S ≠ 0 → S ⊆ T) := by
  obtain ⟨i,hi⟩ := hne
  have hit := hb hi
  have hij : i ≠ j := fun h => hj (h ▸ hit)
  have hsmall : r ≤ (T.erase i).card := by rw [card_erase_of_mem hit];omega
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq hsmall
  have hd' : Disjoint (T.erase i) Y :=
    disjoint_of_subset_left ((erase_subset _ _).trans (subset_insert j _)) hd
  obtain ⟨l,hl⟩ := cube_exists K hR hd' (hc.trans hy.symm)
  have hia : i ∉ T.erase i ∪ Y := by
    have hiY := disjoint_left.mp hd (mem_insert_of_mem hit)
    simp [hiY]
  have hja : j ∉ T.erase i ∪ Y := by
    have hjY := disjoint_left.mp hd (mem_insert_self _ _)
    simp [hjY,hj]
  have hcube := hl.add hR hia hja hij
  rw [insert_erase hit] at hcube
  have hsupport := hcube.inside
  rw [union_insert,← insert_union,hT] at hsupport
  obtain ⟨v,hv⟩ := hsupport.realize hh
  let P := B ∪ insert i R
  have hrp : insert i R ⊆ P := subset_union_right
  have hpc := card_le_card hrp
  have hcount := card_insert_of_notMem (show i ∉ R from (subset_erase.mp hR).2)
  have hpt : P ⊆ T := union_subset hb (insert_subset_iff.mpr ⟨hit,(subset_erase.mp hR).1⟩)
  refine ⟨P,subset_union_left,hpt,by omega,v,?_,(hv T).trans hcube.start,?_,?_,?_⟩
  · funext S
    change moment v S.val = 0
    rw [hv]
    by_contra hn
    have hh' := (hcube.detects _ hn).1
    have ht := (mem_shadow.mp S.property).1
    omega
  · intro S hs
    rw [hv] at hs
    exact hsupport.subset hs
  · intro S hbs hse hs
    rw [hv] at hs
    have hjs : j ∉ S := by
      rcases hl.inside.hits_one hia hja hij hs with hx | hx
      · exact hx.2.1
      exact (hx.2.1 (hbs hi)).elim
    have hst : S ⊆ T := fun _ hu =>
      (mem_insert.mp (hse hu)).resolve_left (fun hh => hjs (hh ▸ hu))
    exact ⟨union_subset hbs ((hcube.detects _ hs).2.mpr hst),hst⟩
  intro S hps hs
  rw [hv] at hs
  exact (hcube.detects _ hs).2.mp (hrp.trans hps)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.facet_trade
