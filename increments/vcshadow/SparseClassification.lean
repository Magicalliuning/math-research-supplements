import SparseUpper

/-!
# A mixed-rank case of Zhao and Ge, Conjecture 4.1

At most d+1 members may exceed size d+1. All but one of these have
an external transversal of size ≤ d+1 meeting the other members.
On 2d+3 points the transversal condition is automatic.
-/
namespace VCShadow
open Finset

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {d : ℕ}
    {B C Q : Finset α}

def larger (d : ℕ) (F : Finset (Finset α)) :=
  F.filter fun A => d+1 < A.card

def CoveredExcept (d : ℕ) (F : Finset (Finset α)) (B : Finset α) : Prop :=
  ∀ C ∈ larger d F, C ≠ B → ∃ E, Blocker d F C E

omit [DecidableEq α] in
theorem larger_mono (hg : G ⊆ F) : larger d G ⊆ larger d F :=
  fun _ h => mem_filter.mpr ⟨hg (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem CoveredExcept.sub (h : CoveredExcept d F B) (hg : G ⊆ F) :
    CoveredExcept d G B := by
  intro C hc hn
  obtain ⟨E,he,hd,ha⟩ := h C (larger_mono hg hc) hn
  exact ⟨E,he,hd,fun A hA => ha A (hg hA)⟩

theorem CoveredExcept.tests (h : CoveredExcept d F B) (hv : F.vcDim ≤ d) :
    Nonempty (Tests d F (exceptions d F B)) := by
  have hex (C : exceptions d F B) : ∃ E, Blocker d F C.val E := by
    obtain ⟨hc,hl,hn⟩ := mem_filter.mp C.property
    exact h _ (mem_filter.mpr ⟨hc,hl⟩) hn
  choose E he using hex
  choose P hm hp using fun C => blocker_pattern hv (he C)
  exact ⟨⟨E,P,he,hm,hp⟩⟩

theorem exceptions_small (hb : B ∈ larger d F) (hk : (larger d F).card ≤ d+1) :
    (exceptions d F B).card ≤ d := by
  have hs : exceptions d F B ⊆ (larger d F).erase B := by
    intro A ha
    obtain ⟨ha',hl,hn⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨ha',hl⟩⟩
  have := card_le_card hs
  have := card_erase_add_one hb
  omega

variable [Fintype α]

theorem sparse_tight_uniform (hd : 1 ≤ d) (ht : Tight d F) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+1)
    (h : CoveredExcept d F B) : ∀ A ∈ F, A.card = d+1 := by
  intro A ha
  by_contra hn
  have hA := hl _ ha
  have ha' : A ∈ larger d F := mem_filter.mpr ⟨ha,by omega⟩
  have he : ∃ D ∈ larger d F, CoveredExcept d F D := by
    by_cases hb : B ∈ larger d F
    · exact ⟨B,hb,h⟩
    · exact ⟨A,ha',fun C hc _ => h C hc (fun he => hb (he ▸ hc))⟩
  obtain ⟨D,hD,hc⟩ := he
  obtain ⟨t⟩ := hc.tests hv
  obtain ⟨hdf,hbig⟩ := mem_filter.mp hD
  exact t.not_tight (exceptions_small hD hk) hd hac hv hl hdf hbig ht

theorem sparse_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+1)
    (h : CoveredExcept d F B) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hs : F.card < (shadow d F).card
  · exact ⟨hs.le,fun he => (hs.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl (le_of_not_gt hs)
  have ha := hac.subfamily hg
  have hv' := subfamily_vc hv hg
  have hl' := hl.subfamily hg
  have hr := sparse_tight_uniform hd ht ha hv' hl'
    ((card_le_card (larger_mono hg)).trans hk) (h.sub hg)
  obtain ⟨r,U,hdr,huc,he⟩ := (uniform_shadow hd ht.nonempty ha hv' hl' hr).2.mp ht.equal
  have lay : Layer d F :=
    ⟨r,U,hdr,huc,eq_of_layer_subset hac hv hdr huc (he ▸ hg)⟩
  exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

theorem short_sparse_shadow (hq : Q.card ≤ 2*d+3) (hs : ∀ A ∈ F, A ⊆ Q)
    (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+1) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine sparse_shadow (B := ∅) hd hne hac hv hl hk ?_
  intro C hc _
  obtain ⟨hcf,hbig⟩ := mem_filter.mp hc
  refine ⟨Q \ C,?_,disjoint_sdiff.symm,?_⟩
  · rw [card_sdiff_of_subset (hs C hcf)]
    omega
  · intro A ha hn
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (fun h => hn (hac _ ha _ hcf h))
    obtain ⟨hxa,hxc⟩ := mem_sdiff.mp hx
    exact ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hs A ha hxa,hxc⟩,hxa⟩⟩

end VCShadow
#print axioms VCShadow.Tests.extra
#print axioms VCShadow.sparse_tight_uniform
#print axioms VCShadow.sparse_shadow
#print axioms VCShadow.short_sparse_shadow
