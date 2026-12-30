import DoubleStep

/-!
# Adjacent levels whose larger members meet a specified pair

The only obstruction to a star of projection bounds is an exchange
at the larger rank across the two specified points.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {m k : ℕ} {x y z : α}

def PairCover (m : ℕ) (F : Finset (Finset α)) (x y : α) : Prop :=
  ∀ A ∈ F, A.card = m ∨ (A.card = m+1 ∧ (x ∈ A ∨ y ∈ A))

omit [DecidableEq α] in
theorem PairCover.minimum (h : PairCover m F x y) : ∀ A ∈ F, m ≤ A.card :=
  fun A ha => by have := h A ha;omega

theorem PairCover.fit (h : PairCover m F x y) {Q : Finset α} (hx : x ∉ Q)
    (hy : y ∉ Q) : ∀ A ∈ F, (Q ∩ A).card ≤ m := by
  intro A ha
  have hs : Q ∩ A ⊆ A := inter_subset_right
  rcases h A ha with he | ⟨he,hxy⟩
  · exact (card_le_card hs).trans he.le
  have hl := card_lt_card (show Q ∩ A ⊂ A from ⟨hs,fun hh =>
    hxy.elim (fun hxa => hx (mem_inter.mp (hh hxa)).1)
      (fun hya => hy (mem_inter.mp (hh hya)).1)⟩)
  omega

theorem PairCover.no_high_double (h : PairCover m F x y) (hac : IsAC F)
    (hne : x ≠ y) (hyz : y ≠ z)
    (hn : ∀ T ∈ twins x y F, T.card ≠ m) :
    ∀ T ∈ double y (cut x z F), T.card < m := by
  intro T ht
  by_contra! hm
  obtain ⟨hyt,h0,h1⟩ := mem_double.mp ht
  obtain ⟨A,ha,hA⟩ := in_cut.mp h1
  obtain ⟨B,hb,hB⟩ := in_cut.mp h0
  have hsA : insert y T ⊆ A := hA.symm.subset.trans
    ((erase_subset _ _).trans (erase_subset _ _))
  have hsB : T ⊆ B := hB.symm.subset.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hyb : y ∉ B := fun hh => hyt (hB ▸ mem_erase.mpr
    ⟨hyz,mem_erase.mpr ⟨hne.symm,hh⟩⟩)
  have hxt : x ∉ T := fun hh => notMem_erase _ _
    (mem_erase.mp (hB.symm.subset hh)).2
  have hca := card_insert_of_notMem hyt
  have hle := card_le_card hsA
  have haa := h A ha
  have heA := eq_of_subset_of_card_le hsA (by omega)
  have htc : T.card = m := by omega
  have hxb : x ∈ B := by
    rcases h B hb with he | ⟨_,hh⟩
    · have het := eq_of_subset_of_card_le hsB (by omega)
      have heq := hac _ hb _ ha (het.symm.subset.trans ((subset_insert _ _).trans hsA))
      exact (hyb (heq.symm ▸ hsA (mem_insert_self _ _))).elim
    exact hh.resolve_right hyb
  have hcb := h B hb
  have heB := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxb,hsB⟩)
    (by rw [card_insert_of_notMem hxt];omega)
  exact hn T ((twins_iff hac).mpr ⟨hxt,hyt,heB.symm ▸ hb,heA.symm ▸ ha,hne⟩) htc

variable [Fintype α]

theorem PairCover.primary (h : PairCover m F x y) (hdm : k+1 ≤ m)
    (hv : F.vcDim ≤ k+1) :
    (cut x y F).card ≤ (cut x y (shadow (k+1) F)).card := by
  rw [cut_as_trace,cut_as_trace]
  exact fitted_projection hdm hv
    (h.fit (fun hh => notMem_erase _ _ (mem_erase.mp hh).2) (notMem_erase _ _)) h.minimum

theorem PairCover.star_bound (h : PairCover m F x y) (hdm : k+1 ≤ m)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hne : x ≠ y)
    (hn : ∀ T ∈ twins x y F, T.card ≠ m) (z : α) :
    (cut x z F).card ≤ (cut x z (shadow (k+1) F)).card := by
  by_cases hyz : y = z
  · subst z;exact h.primary hdm hv
  have hh := h.no_high_double hac hne hyz hn
  rw [cut_as_trace] at hh
  rw [cut_as_trace,cut_as_trace]
  have hy : y ∈ (univ.erase x).erase z :=
    mem_erase.mpr ⟨hyz,mem_erase.mpr ⟨hne.symm,mem_univ _⟩⟩
  exact one_more_cut hdm hv hh h.minimum hy (h.fit
    (fun hh => notMem_erase _ _ (mem_erase.mp (mem_erase.mp hh).2).2) (notMem_erase _ _))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.PairCover.star_bound
