import ShadowExterior

/-!
# Two-sided tests for inclusion independence

At each member it suffices to bound the VC dimension either inside
the member or outside every larger member, at the rank of the member
being tested. Different members may use different tests.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
variable {d r : ℕ} {A : Finset α}

def InsideAt (d : ℕ) (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∀ S ⊆ A, (shadow A.card F).Shatters S → S.card ≤ d

def EitherTest (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, InsideAt d F A ∨ ∀ B ∈ F, A.card < B.card → OutsideVC d A.card F B

def EitherPlus (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, InsideAt d F A ∨
    ∀ B ∈ F, A.card < B.card → ∀ i : α, OutsideVC d A.card F (B.erase i)

theorem EitherPlus.subfamily (h : EitherPlus d F) (hgf : G ⊆ F) : EitherPlus d G := by
  intro A ha
  rcases h A (hgf ha) with hi | ho
  · exact Or.inl fun S hs hh => hi S hs (hh.mono_left (shadow_mono hgf))
  · exact Or.inr fun B hb hh i => (ho _ (hgf hb) hh i).mono hgf Subset.rfl

theorem plus_to_weak (h : ∀ B ∈ F, A.card < B.card →
    ∀ i : α, OutsideVC d A.card F (B.erase i)) :
    ∀ B ∈ F, A.card < B.card → OutsideVC d A.card F B := by
  intro B hb hh
  obtain ⟨i, _⟩ := card_pos.mp (show 0 < B.card by omega)
  exact (h B hb hh i).mono Subset.rfl (erase_subset _ _)

theorem EitherPlus.weak (h : EitherPlus d F) : EitherTest d F :=
  fun A ha => (h A ha).imp_right plus_to_weak

theorem residual_shatters {ν : shadow r F → ℚ} {S : Finset α}
    (hdot : ∑ R ∈ residual F r, ν R * ν R = 0) (hs : moment ν S ≠ 0)
    (hmin : ∀ U ⊆ S, U.card < S.card → moment ν U = 0) : F.Shatters S := by
  intro T ht
  have hu := union_sdiff_of_subset ht
  have hne : cell ν T (S \ T) ≠ 0 := by
    rw [cell_formula ν _ _ disjoint_sdiff (by rw [hu]; exact hmin), hu]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs
  by_contra hn
  apply hne
  refine sum_eq_zero ?_
  intro R _
  by_cases hr : R.val ∈ F
  · apply if_neg
    rintro ⟨htr, hd⟩
    apply hn
    refine ⟨R.val, hr, Subset.antisymm ?_ (subset_inter ht htr)⟩
    intro i hi
    by_contra hni
    exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).1, hni⟩) (mem_inter.mp hi).2
  · simp [residual_vanish hdot R hr]

variable [Fintype α]

theorem either_zero {ν : shadow A.card F → ℚ} (hvc : F.vcDim ≤ d)
    (he : InsideAt d F A ∨ ∑ R ∈ residual F A.card, ν R * ν R = 0)
    (hdr : d ≤ A.card) (hz : ∀ T : Finset α, T.card = d → moment ν T = 0) :
    moment ν A = 0 := by
  suffices hh : ∀ S ⊆ A, moment ν S = 0 from hh _ Subset.rfl
  intro S hs
  generalize hk : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_contra hn
    have hmin (U : Finset α) (hu : U ⊆ S) (hc : U.card < S.card) : moment ν U = 0 :=
      ih U.card (by omega) U (hu.trans hs) rfl
    apply hn
    apply uniform_moments hdr hz
    rcases he with hi | hdot
    · exact hi S hs (shatters_of_min_moment hn hmin)
    · exact (residual_shatters hdot hn hmin).card_le_vcDim.trans hvc

theorem EitherTest.injective (h : EitherTest d F) (hac : IsAC F) (hsize : Large d F)
    (hvc : F.vcDim ≤ d) : Function.Injective (incidence d F) := by
  intro μ ν heq
  let ρ := μ - ν
  have hρ : incidence d F ρ = 0 := by unfold ρ; rw [map_sub, heq, sub_self]
  suffices hz : ρ = 0 from sub_eq_zero.mp hz
  funext A
  generalize hk : A.val.card = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    have hs (B : F) (hb : B.val.card < A.val.card) : ρ B = 0 :=
      ih B.val.card (by omega) B rfl
    have ha : A.val ∈ shadow A.val.card F :=
      mem_shadow.mpr ⟨rfl, A.val, A.property, Subset.rfl⟩
    have hdr := Nat.le_of_succ_le (hsize _ A.property)
    let low := lowerFamily d A.val.card ρ
    have hzero (T : Finset α) (ht : T.card = d) : moment low T = 0 :=
      (lowerFamily_moment hdr hs ht).trans (exact_moments_zero hρ T ht)
    have hm := either_zero (A := A.val) hvc
      ((h _ A.property).imp_right (fun ho => residual_dot_family hac hdr ho ρ low hzero))
      hdr hzero
    exact (lowerFamily_at_member hac ρ A ha (d := d)).symm.trans
      ((moment_member low (shadow_ac _ _) ⟨A.val,ha⟩).symm.trans hm)

theorem either_inequality (h : EitherTest d F) (hac : IsAC F) (hsize : Large d F)
    (hvc : F.vcDim ≤ d) : F.card ≤ (shadow d F).card :=
  card_le_shadow_of_injective (h.injective hac hsize hvc)

theorem mixed_upper_bound {Q : Finset α} (hs : ∀ B ∈ F, B ⊆ Q)
    (hlevels : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (Q \ B).card ≤ d)
    (hac : IsAC F) (hsize : Large d F) (hvc : F.vcDim ≤ d) :
    F.card ≤ (shadow d F).card := by
  apply either_inequality _ hac hsize hvc
  exact fun A ha => Or.inr fun B hb hlt => outside_of_few hs (hlevels A ha B hb hlt)

theorem short_ground_bound {Q : Finset α} (hs : ∀ B ∈ F, B ⊆ Q)
    (hq : Q.card ≤ 2*d+2) (hac : IsAC F) (hsize : Large d F) (hvc : F.vcDim ≤ d) :
    F.card ≤ (shadow d F).card := by
  apply mixed_upper_bound hs _ hac hsize hvc
  intro A ha B hb hlt
  have := hsize A ha
  rw [card_sdiff_of_subset (hs B hb)]
  omega

end VCShadow
