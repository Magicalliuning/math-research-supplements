import IntervalBridge

/-!
# Counting projected rows after ordered truncation

Keep every short row unchanged and truncate each long row to its
highest m points in the same injective order. The distinct resulting
rows are independent for inclusion tests through order d, even when
the truncated family itself no longer obeys the VC bound.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F H : Finset (Finset α)}
    {Q X : Finset α} {d m : ℕ} {w : α → ℕ} {μ : H → ℚ}

def Clip (w : α → ℕ) (m : ℕ) (A X : Finset α) : Prop :=
  (A.card < m ∧ X = A) ∨ TopRow w m A X

omit [DecidableEq α] in
theorem Clip.sub {A : Finset α} (h : Clip w m A X) : X ⊆ A :=
  h.elim (fun hh => hh.2.subset) (fun hh => hh.1)

omit [DecidableEq α] in
theorem Clip.size {A : Finset α} (h : Clip w m A X) : X.card ≤ m :=
  h.elim (fun hh => by rw [hh.2];exact hh.1.le) (fun hh => hh.2.1.le)

omit [DecidableEq α] in
theorem Clip.full {A : Finset α} (h : Clip w m A X) (hs : A.card ≤ m) : X = A :=
  h.elim (fun hh => hh.2) (fun hh => eq_of_subset_of_card_le hh.1 (hs.trans hh.2.1.ge))

omit [DecidableEq α] in
theorem Clip.large {A : Finset α} (h : Clip w m A X) (hs : m ≤ A.card) :
    TopRow w m A X := h.resolve_left fun hh => hh.1.not_ge hs

theorem recorded_zero (hv : F.vcDim ≤ d)
    (hz : ∀ T : Finset α, T.card ≤ d → moment μ T = 0)
    (hr : ∀ A : H, μ A ≠ 0 → Recorded F X A.val) : moment μ X = 0 := by
  suffices hh : ∀ S ⊆ X, moment μ S = 0 from hh X Subset.rfl
  intro S hs
  generalize hc : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_contra hn
    have hsh : F.Shatters S := by
      intro P hp
      obtain ⟨A,ha,he⟩ := VCShadow.moment_trace_on_support (μ := μ) (S := S) hn
        (fun U hu hlt => ih U.card (by omega) U (hu.trans hs) rfl) hp
      obtain ⟨B,hb,he'⟩ := (hr A ha).restrict hs
      exact ⟨B,hb,he'.trans he⟩
    exact hn (hz S (hsh.card_le_vcDim.trans hv))

theorem max_row_zero (hx : X ∈ H) (hm : X.card = m)
    (hh : ∀ Y ∈ H, Y.card ≤ m) (hz : moment μ X = 0) : μ ⟨X,hx⟩ = 0 := by
  unfold moment at hz
  rw [sum_eq_single (⟨X,hx⟩ : H)] at hz
  · simpa using hz
  · intro A _ hn
    exact if_neg (fun hs => hn (Subtype.ext
      (eq_of_subset_of_card_le hs ((hh _ A.property).trans hm.ge)).symm))
  intro hn
  exact (hn (mem_univ _)).elim

theorem clip_high_zero (hv : F.vcDim ≤ d) (hm : 0 < m)
    (h : ∀ X ∈ H, ∃ A ∈ F, Clip w m A X)
    (hz : ∀ T : Finset α, T.card ≤ d → moment μ T = 0) :
    ∀ A : H, μ A ≠ 0 → A.val.card < m := by
  classical
  have hh (Y : Finset α) (hy : Y ∈ H) : Y.card ≤ m := by
    obtain ⟨A,_,ha⟩ := h Y hy
    exact ha.size
  intro A hA
  by_contra! hlarge
  let G := univ.filter fun B : H => μ B ≠ 0 ∧ B.val.card = m
  let score := fun B : H => if hb : B.val.Nonempty then B.val.inf' hb w else 0
  obtain ⟨X,hx,hmax⟩ := G.exists_max_image score
    ⟨A,mem_filter.mpr ⟨mem_univ _,hA,le_antisymm (hh _ A.property) hlarge⟩⟩
  obtain ⟨_,hne,hxc⟩ := mem_filter.mp hx
  have hxp : X.val.Nonempty := card_pos.mp (hxc.symm ▸ hm)
  apply hne
  apply max_row_zero X.property hxc hh
  refine recorded_zero hv hz ?_
  intro Y hy
  obtain ⟨C,hc,hclip⟩ := h Y.val Y.property
  rcases hclip with ⟨_,he⟩ | htop
  · exact ⟨C,hc,by rw [he]⟩
  have hyp : Y.val.Nonempty := card_pos.mp (htop.2.1.symm ▸ hm)
  have hle := hmax Y (mem_filter.mpr ⟨mem_univ _,hy,htop.2.1⟩)
  simp only [score,dif_pos hyp,dif_pos hxp] at hle
  refine ⟨C,hc,Subset.antisymm ?_ (inter_subset_inter Subset.rfl htop.1)⟩
  intro i hi
  obtain ⟨hix,hic⟩ := mem_inter.mp hi
  refine mem_inter.mpr ⟨hix,?_⟩
  by_contra hn
  have h1 := hle.trans (inf'_le w hix)
  have h2 : w i < Y.val.inf' hyp w := le_inf' _ w (fun j hj => htop.2.2 j hj i hic hn)
  exact h2.not_ge h1

theorem clip_zero [Fintype α] (hv : F.vcDim ≤ d) (hm : 0 < m)
    (h : ∀ X ∈ H, ∃ A ∈ F, Clip w m A X)
    (hz : ∀ T : Finset α, T.card ≤ d → moment μ T = 0) : μ = 0 := by
  have hh := clip_high_zero hv hm h hz
  apply low_zero_any (le_refl H.vcDim)
  intro S _
  apply recorded_zero hv hz
  intro X hx
  obtain ⟨A,ha,hc⟩ := h X.val X.property
  rcases hc with ⟨_,he⟩ | htop
  · exact ⟨A,ha,by rw [he]⟩
  exact ((hh X hx).ne htop.2.1).elim

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.clip_zero
