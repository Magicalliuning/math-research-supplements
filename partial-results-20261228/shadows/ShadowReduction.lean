import ShadowClosure
import ShadowLayer

/-!
# Conditions sufficient for the inequality and the full equality statement

The internal VC condition and positive constant-weight condition
are independent sufficient criteria, not assumptions of the conjecture.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α]
variable {F G : Finset (Finset α)} {d : ℕ}

theorem InternalVC.subfamily (h : InternalVC d F) (hsub : G ⊆ F) :
    InternalVC d G := by
  intro A ha S hs hh
  exact h A (hsub ha) S hs (hh.mono_left (shadow_mono hsub))

theorem internal_of_difference
    (h : ∀ A ∈ F, ∀ B ∈ F, (B \ A).card ≤ d) : InternalVC d F := by
  intro A ha S hs hsh
  obtain ⟨U, hu, hsu⟩ := hsh (empty_subset S)
  obtain ⟨huA, B, hb, hub⟩ := mem_shadow.mp hu
  have hs' : S ⊆ A \ U := subset_sdiff.mpr ⟨hs, disjoint_iff_inter_eq_empty.mpr hsu⟩
  have hu' : U \ A ⊆ B \ A := sdiff_subset_sdiff_left A hub
  have h1 := card_sdiff_add_card_inter A U
  have h2 := card_sdiff_add_card_inter U A
  rw [inter_comm U A] at h2
  have h3 := card_le_card hs'
  have h4 := (card_le_card hu').trans (h A ha B hb)
  omega

theorem internal_of_uniform {r : ℕ} (hvc : F.vcDim ≤ d)
    (hr : ∀ A ∈ F, A.card = r) : InternalVC d F := by
  intro A ha S _ hsh
  have hsub : shadow A.card F ⊆ F := by
    intro T ht
    obtain ⟨hc, B, hb, htb⟩ := mem_shadow.mp ht
    have htB := eq_of_subset_of_card_le htb (by rw [hc, hr _ ha, hr _ hb])
    rwa [htB]
  exact (hsh.mono_left hsub).card_le_vcDim.trans hvc

variable [Fintype α]

theorem internal_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) (hin : InternalVC d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine ⟨internal_shadow_bound hac hsize hin, ?_, layer_eq_card⟩
  intro he
  obtain ⟨G, hgf, ht⟩ := exists_tight hd hne hsize he.ge
  obtain ⟨p, hp⟩ := ht.internal_uniform (hac.subfamily hgf) (hsize.subfamily hgf)
    (hin.subfamily hgf)
  have hl := (uniform_shadow hd ht.nonempty (hac.subfamily hgf) (subfamily_vc hvc hgf)
    (hsize.subfamily hgf) hp).2.mp ht.equal
  obtain ⟨r, Q, hr, hq, hg⟩ := hl
  exact ⟨r, Q, hr, hq, eq_of_layer_subset hac hvc hr hq (hg ▸ hgf)⟩

theorem difference_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F)
    (h : ∀ A ∈ F, ∀ B ∈ F, (B \ A).card ≤ d) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) :=
  internal_shadow hd hne hac hvc hsize (internal_of_difference h)

omit [Fintype α] in
theorem internal_failure (hvc : F.vcDim ≤ d) (hin : ¬ InternalVC d F) :
    ∃ A ∈ F, ∃ S ⊆ A, S.card = d + 1 ∧ (shadow A.card F).Shatters S ∧
      ∃ P ⊆ S, (∀ B ∈ F, S ∩ B ≠ P) ∧
        ∃ B ∈ F, A.card < B.card ∧ ∃ R ⊆ B, R.card = A.card ∧ S ∩ R = P := by
  unfold InternalVC at hin
  push Not at hin
  obtain ⟨A, ha, U, hua, hsh, hu⟩ := hin
  obtain ⟨S, _, hsu, hs⟩ :=
    exists_subsuperset_card_eq (empty_subset U) (n := d + 1) (by simp) hu
  have hsh' := hsh.mono_right hsu
  obtain ⟨P, hp⟩ := exists_missing hvc hs
  obtain ⟨R, hr, hsr⟩ := hsh' hp.sub
  obtain ⟨hrc, B, hb, hrb⟩ := mem_shadow.mp hr
  have hlt : A.card < B.card := by
    by_contra! hn
    have he := eq_of_subset_of_card_le hrb (hrc.symm ▸ hn)
    exact hp.absent B hb (he ▸ hsr)
  exact ⟨A, ha, S, hsu.trans hua, hs, hsh', P, hp.sub, hp.absent,
    B, hb, hlt, R, hrb, hrc, hsr⟩

/-- The obstruction conditions are necessary for a counterexample.
    Existence of such a family is left open here. -/
def Obstruction (d : ℕ) (F : Finset (Finset α)) : Prop :=
  IsAC F ∧ F.vcDim ≤ d ∧ Large d F ∧ Tight d F ∧ ¬ InternalVC d F ∧
    ¬ ∃ (w : α → ℚ) (c : ℚ), Balanced d F w c

theorem conjecture_iff_no_obstruction :
    Conjecture ↔ ¬ ∃ (n d : ℕ), 1 ≤ d ∧ ∃ F : Finset (Finset (Fin n)), Obstruction d F := by
  rw [conjecture_iff_tight]
  constructor
  · rintro h ⟨n, d, hd, F, hac, hvc, hsize, ht, hn, _⟩
    obtain ⟨r, Q, _, _, he⟩ := h n d hd F hac hvc hsize ht
    apply hn
    apply internal_of_uniform (r := r) hvc
    rw [he]
    exact fun _ ha => (mem_powersetCard.mp ha).2
  · intro hn n d hd F hac hvc hsize ht
    by_contra hl
    apply hn
    refine ⟨n, d, hd, F, hac, hvc, hsize, ht, ?_, ?_⟩
    · intro hi
      exact hl ((internal_shadow hd ht.nonempty hac hvc hsize hi).2.mp ht.equal)
    · rintro ⟨w, c, hb⟩
      exact hl ((weighted_shadow hd ht.nonempty hac hvc hsize w c hb.pos hb.total).2.mp ht.equal)

end VCShadow
