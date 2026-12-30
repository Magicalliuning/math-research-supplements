import CoveredPair

/-!
# A pair cover without an exchange at the upper rank

All exchange families through the first point have their own upper
rank covered by the second point. Thus an unconditional theorem for
one point suffices here, in all dimensions.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {m k : ℕ} {x y z : α}

theorem PairCover.lower (h : PairCover m F x y) (hk : 1 ≤ k)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hn : ∀ T ∈ twins x y F, T.card ≠ m) (hz : (twins x z F).Nonempty) :
    (twins x z F).card ≤ (shadow k (twins x z F)).card ∧
    ((twins x z F).card = (shadow k (twins x z F)).card ↔ Layer k (twins x z F)) := by
  refine adjacent_shadow (r := m-1) (x := y) hk hz (twins_ac hac x z)
    (double_vc (project_vc hv x) z) (twins_rank hac hl x z) ?_
  intro T ht
  obtain ⟨hxt,hzt,_,hz',hxz⟩ := (twins_iff hac).mp ht
  have htlarge := twins_rank hac hl x z T ht
  have he := card_insert_of_notMem hzt
  rcases h _ hz' with hc | ⟨hc,hxy⟩
  · exact Or.inl (by omega)
  have hy : y ∈ insert z T := hxy.resolve_left (by simp [hxt,hxz])
  have hyz : y ≠ z := by
    intro hh
    subst z
    exact hn T ht (by omega)
  exact Or.inr ⟨by omega,(mem_insert.mp hy).resolve_left hyz⟩

theorem PairCover.exact_at (h : PairCover m F x y) (hk : 1 ≤ k) (hdm : k+1 ≤ m)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (hne : x ≠ y)
    (hn : ∀ T ∈ twins x y F, T.card ≠ m) (hbad : (shadow (k+1) F).card ≤ F.card) :
    ExactAt k F x := by
  intro z hz
  have h1 := cut_identity hac x z
  have h2 := cut_identity (shadow_ac (k+1) F) x z
  have h3 := h.star_bound hdm hac hv hne hn z
  have hge : (twins x z (shadow (k+1) F)).card ≤ (twins x z F).card := by omega
  obtain ⟨hzx,A,ha,hxa,hza⟩ := mem_nbr.mp hz
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,z} from fun hs => by
    have := (hl _ ha).trans ((card_le_card hs).trans card_le_two)
    omega)
  obtain ⟨hwa,hwn⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at hwn
  obtain ⟨T,ht,_⟩ := mem_used.mp (shadow_twins_support hk hl hzx.symm ha hxa hza hwa
    hwn.1 hwn.2)
  have hnon := card_pos.mp ((card_pos.mpr (show (twins x z (shadow (k+1) F)).Nonempty from
    ⟨T,ht⟩)).trans_le hge)
  obtain ⟨hle,hiff⟩ := h.lower hk hac hv hl hn hnon
  have hs := shadow_twins (k := k) hac x z
  have := card_le_card hs
  exact ⟨hz,hiff.mp (by omega),eq_of_subset_of_card_le hs (hge.trans hle)⟩

theorem PairCover.no_upper_swap (h : PairCover m F x y) (hk : 1 ≤ k) (hdm : k+1 ≤ m)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hn : ∀ T ∈ twins x y F, T.card ≠ m) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  by_cases hxy : x = y
  · subst y
    exact adjacent_shadow (r := m) (x := x) (by omega) hne hac hv hl (fun A ha => by
      simpa using h A ha)
  by_cases hx : x ∈ usedPoints F
  · by_cases hlt : F.card < (shadow (k+1) F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have he := h.exact_at hk hdm hac hv hl hxy hn (le_of_not_gt hlt)
    have hlayer := he.layer hk hx hac hv hl
    exact ⟨(layer_eq_card hlayer).le,fun _ => hlayer,layer_eq_card⟩
  refine adjacent_shadow (r := m) (x := y) (by omega) hne hac hv hl ?_
  intro A ha
  exact (h A ha).imp_right (fun hh =>
    ⟨hh.1,hh.2.resolve_left (fun hxa => hx (in_used ha hxa))⟩)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.PairCover.no_upper_swap
