import ShadowMultiplicity

/-!
# Equality of profile counts up to reflection
-/

namespace VCShadow.Blocks

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {X Y : Finset α}
variable {d p q u v : ℕ} {K : Finset (ℕ × ℕ)} {P Q : ℕ × ℕ}

def fold (p q : ℕ) (P : ℕ × ℕ) : ℕ × ℕ :=
  (min P.1 (p-P.1), min P.2 (q-P.2))

def band (K : Finset (ℕ × ℕ)) (p q u v : ℕ) : Finset (ℕ × ℕ) :=
  (rect K p q u v).filter (fun P => ¬ (u+1 ≤ P.1 ∧ P.1+(u+1) ≤ p))

def part (K : Finset (ℕ × ℕ)) (p q : ℕ) (D : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  K.filter (fun P => fold p q P = D)

theorem band_count (K : Finset (ℕ × ℕ)) (p q u v : ℕ) :
    (rect K p q (u+1) v).card + (band K p q u v).card = (rect K p q u v).card := by
  have he : rect K p q (u+1) v = (rect K p q u v).filter
      (fun P => u+1 ≤ P.1 ∧ P.1+(u+1) ≤ p) := by
    ext P
    simp only [mem_filter, rect]
    constructor
    · rintro ⟨hk,h1,h2,h3,h4⟩
      exact ⟨⟨hk, by omega, by omega, h3, h4⟩, h1, h2⟩
    · rintro ⟨⟨hk,_,_,h3,h4⟩,h1,h2⟩
      exact ⟨hk,h1,h2,h3,h4⟩
  rw [he]
  exact card_filter_add_card_filter_not _

theorem part_count (K : Finset (ℕ × ℕ)) (p q u v : ℕ)
    (hb : ∀ P ∈ K, P.1 ≤ p ∧ P.2 ≤ q) :
    (band K p q u (v+1)).card + (part K p q (u,v)).card = (band K p q u v).card := by
  have he : band K p q u (v+1) = (band K p q u v).filter
      (fun P => v+1 ≤ P.2 ∧ P.2+(v+1) ≤ q) := by
    ext P
    simp only [band, mem_filter, rect]
    constructor
    · rintro ⟨⟨hk,h1,h2,h3,h4⟩,hn⟩
      exact ⟨⟨⟨hk,h1,h2,by omega,by omega⟩,hn⟩,h3,h4⟩
    · rintro ⟨⟨⟨hk,h1,h2,_,_⟩,hn⟩,h3,h4⟩
      exact ⟨⟨hk,h1,h2,h3,h4⟩,hn⟩
  have he' : part K p q (u,v) = (band K p q u v).filter
      (fun P => ¬ (v+1 ≤ P.2 ∧ P.2+(v+1) ≤ q)) := by
    ext P
    simp only [part, band, rect, mem_filter, fold, Prod.mk.injEq]
    by_cases hk : P ∈ K
    · have hx := hb _ hk
      simp only [hk, true_and]
      omega
    · simp [hk]
  rw [he, he']
  exact card_filter_add_card_filter_not _

theorem System.parts (h : System F X Y) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hl : Large d F) (he : F.card = (shadow d F).card)
    (D : ℕ × ℕ) :
    (part (grid F X Y) X.card Y.card D).card =
      (part (grid (shadow d F) X Y) X.card Y.card D).card := by
  have hr := h.rect_eq hac hvc hl he
  have hb (u v : ℕ) : (band (grid F X Y) X.card Y.card u v).card =
      (band (grid (shadow d F) X Y) X.card Y.card u v).card := by
    have h1 := band_count (grid F X Y) X.card Y.card u v
    rw [hr, hr] at h1
    exact Nat.add_left_cancel (h1.trans (band_count _ _ _ _ _).symm)
  rcases D with ⟨u,v⟩
  have h2 := part_count (grid F X Y) X.card Y.card u v (fun _ hp => grid_bounds hp)
  rw [hb, hb] at h2
  exact Nat.add_left_cancel (h2.trans (part_count _ _ _ _ _ (fun _ hp => grid_bounds hp)).symm)

theorem System.swap (h : System F X Y) : System F Y X := by
  refine ⟨h.disj.symm, fun A ha => by rw [union_comm]; exact h.supp A ha, ?_⟩
  intro P hp A ha B hb hca hcb
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hp
  rw [union_comm]
  exact h.full (prof X Y U) (mem_image_of_mem _ hu) B hb A ha hcb hca

theorem grid_swap (hp : P ∈ grid F X Y) : (P.2,P.1) ∈ grid F Y X := by
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨A, ha, rfl⟩

theorem System.same_fold (h : System F X Y) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hl : Large d F) (he : F.card = (shadow d F).card)
    (hp : P ∈ grid F X Y) :
    ∃ Q ∈ grid (shadow d F) X Y, fold X.card Y.card P = fold X.card Y.card Q := by
  have hc := h.parts hac hvc hl he (fold X.card Y.card P)
  have hpos : 0 < (part (grid F X Y) X.card Y.card (fold X.card Y.card P)).card :=
    card_pos.mpr ⟨P, mem_filter.mpr ⟨hp,rfl⟩⟩
  rw [hc] at hpos
  obtain ⟨Q,hq⟩ := card_pos.mp hpos
  exact ⟨Q,(mem_filter.mp hq).1,(mem_filter.mp hq).2.symm⟩

theorem System.other_fold (h : System F X Y) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hl : Large d F) (he : F.card = (shadow d F).card)
    (hp : P ∈ grid (shadow d F) X Y) (hq : Q ∈ grid (shadow d F) X Y)
    (hne : P ≠ Q) (A : ℕ × ℕ) (ha : fold X.card Y.card A = fold X.card Y.card P) :
    ∃ B ∈ grid F X Y, B ≠ A ∧ fold X.card Y.card B = fold X.card Y.card Q := by
  let D := fold X.card Y.card Q
  have hc := h.parts hac hvc hl he D
  by_cases hd : fold X.card Y.card A = D
  · have hlt : 1 < (part (grid (shadow d F) X Y) X.card Y.card D).card := by
      by_contra! hn
      exact hne (card_le_one.mp hn P (mem_filter.mpr ⟨hp,ha.symm.trans hd⟩)
        Q (mem_filter.mpr ⟨hq,rfl⟩))
    rw [← hc] at hlt
    obtain ⟨B,hb,hne'⟩ := exists_mem_ne hlt A
    exact ⟨B,(mem_filter.mp hb).1,hne',(mem_filter.mp hb).2⟩
  · have hlt : 0 < (part (grid (shadow d F) X Y) X.card Y.card D).card :=
      card_pos.mpr ⟨Q, mem_filter.mpr ⟨hq,rfl⟩⟩
    rw [← hc] at hlt
    obtain ⟨B,hb⟩ := card_pos.mp hlt
    obtain ⟨hm,hf⟩ := mem_filter.mp hb
    exact ⟨B,hm,fun hh => hd (hh ▸ hf),hf⟩

theorem reflected (hp : P.1 ≤ p ∧ P.2 ≤ q) (hq : Q.1 ≤ p ∧ Q.2 ≤ q)
    (he : fold p q P = fold p q Q) :
    (P.1 = Q.1 ∨ P.1 + Q.1 = p) ∧ (P.2 = Q.2 ∨ P.2 + Q.2 = q) := by
  simp only [fold, Prod.mk.injEq] at he
  omega

end VCShadow.Blocks
