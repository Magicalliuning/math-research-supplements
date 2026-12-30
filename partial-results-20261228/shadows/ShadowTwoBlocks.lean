import ShadowReflection
import ShadowLayer

/-!
# Shadow inequality and equality classification for two exchangeable blocks

We allow any number of occupied ranks. A profile reflected in just one
coordinate would make the family shatter one more point than allowed,
unless the family already contains a complete layer on one block.
-/

namespace VCShadow.Blocks

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {X Y : Finset α}
variable {d a b k : ℕ}

theorem System.one_side (h : System F X Y) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hl : Large d F) (he : F.card = (shadow d F).card)
    (hp : (a,b) ∈ grid F X Y) (hq : (k,b) ∈ grid (shadow d F) X Y)
    (hx : a + k = X.card) (hy : b + b ≠ Y.card) : Layer d F := by
  have hlarge : d < a + b := h.grid_large hl hp
  have htotal : k + b = d := h.shadow_size hq
  have hka : k < a := by omega
  by_cases hb : b = 0
  · subst b
    have hxr : X.card = a + d := by omega
    have hdr : d < a := by omega
    refine ⟨a, X, hdr, hxr, eq_of_layer_subset hac hvc hdr hxr ?_⟩
    intro A ha
    obtain ⟨hax,hac'⟩ := mem_powersetCard.mp ha
    simpa using h.full _ hp A hax ∅ (empty_subset _) hac' rfl
  have hq' : (k+1,b-1) ∈ grid (shadow d F) X Y :=
    h.lower_profile hp (show k+1 ≤ a by omega) (show b-1 ≤ b by omega) (by omega)
  have hne : (k,b) ≠ (k+1,b-1) := fun heq => by
    have hkk : k = k+1 := congrArg Prod.fst heq
    omega
  have hfold : fold X.card Y.card (a,b) = fold X.card Y.card (k,b) := by
    unfold fold
    apply Prod.ext
    · change min a (X.card - a) = min k (X.card - k)
      rw [show X.card - a = k by omega, show X.card - k = a by omega, min_comm]
    · rfl
  obtain ⟨R, hr, hrp, hrq⟩ := h.other_fold hac hvc hl he hq hq' hne (a,b) hfold
  have hrefl := reflected (grid_bounds hr) (grid_bounds hq') hrq
  simp only at hrefl
  have hra : k ≤ R.1 ∧ R.1 ≤ a := by omega
  have hrb : b < R.2 := by
    by_contra! hn
    exact (h.grid_ac hac) hr hp hrp ⟨hra.2, hn⟩
  have hy' : 2 * b + 1 ≤ Y.card := by omega
  have hs : k + (b+1) ≤ d := by
    apply h.box hvc (by omega : k ≤ X.card) (by omega : b+1 ≤ Y.card)
    intro s hs t ht
    by_cases htb : t ≤ b
    · exact ⟨(a,b), hp, hs.trans hka.le, by change k-s ≤ X.card - a; omega,
        htb, by change b+1-t ≤ Y.card-b; omega⟩
    · exact ⟨R, hr, hs.trans hra.1, by omega, by omega, by omega⟩
  omega

theorem System.all_totals (h : System F X Y) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hl : Large d F) (he : F.card = (shadow d F).card)
    (hn : ¬ Layer d F) (A : Finset α) (ha : A ∈ F) :
    A.card + d = X.card + Y.card := by
  let P := prof X Y A
  have hp : P ∈ grid F X Y := mem_image_of_mem _ ha
  obtain ⟨Q, hq, hf⟩ := h.same_fold hac hvc hl he hp
  have hl' := h.grid_large hl hp
  have ht := h.shadow_size hq
  have hpc : P.1 + P.2 = A.card := split_size h.disj (h.supp _ ha)
  have hboth := reflected (grid_bounds hp) (grid_bounds hq) hf
  by_contra hh
  by_cases hx : P.1 + Q.1 = X.card
  · have hb : P.2 = Q.2 := by omega
    have hq' : (Q.1,P.2) ∈ grid (shadow d F) X Y := by rw [hb]; exact hq
    have hy : P.2 + P.2 ≠ Y.card := by omega
    exact hn (h.one_side (a := P.1) (b := P.2) hac hvc hl he hp hq' hx hy)
  · have ha' : P.1 = Q.1 := by omega
    have hq' : (Q.2,P.1) ∈ grid (shadow d F) Y X := by
      rw [ha']
      exact grid_swap hq
    have hy : P.1 + P.1 ≠ X.card := by omega
    exact hn (h.swap.one_side (a := P.2) (b := P.1) hac hvc hl he (grid_swap hp) hq'
      (by omega : P.2 + Q.2 = Y.card) hy)

variable [Fintype α]

theorem two_blocks_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hl : Large d F) (h : System F X Y) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine ⟨h.inequality hac hvc hl, ?_, layer_eq_card⟩
  intro he
  by_contra hn
  apply hn
  have hr (A : Finset α) (ha : A ∈ F) : A.card = X.card + Y.card - d := by
    have := h.all_totals hac hvc hl he hn A ha
    omega
  exact (uniform_shadow hd hne hac hvc hl hr).2.mp he

end VCShadow.Blocks
