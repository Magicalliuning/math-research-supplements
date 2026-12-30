import BlockApproximation

/-!
# Unconditional stability of the A301743 range under small displacements

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
Only injectivity on the selected set is required. Both the displacement
and the map may depend on the cutoff.
-/

namespace Sum301.BlockApproximation
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy
open scoped Classical

/-- At most h exceptional images at each end of each interval, in
addition to the approximation error and seed points. -/
theorem crossing_bound {B E T S : Finset ℕ} {D h : ℕ} {f : ℕ → ℕ}
    (includeS : S ⊆ E ∪ blocks B D) (inj : Set.InjOn f S)
    (move : ∀ x ∈ S, f x ≤ x+h ∧ x ≤ f x+h) (avoid : ∀ x ∈ S, f x ∉ T) :
    S.card ≤ ((E ∪ blocks B D) \ T).card + E.card + 2*(B.card*h) := by
  let pairs := B ×ˢ Finset.range h
  let L := pairs.image fun z => z.1*D-(z.2+1)
  let R := pairs.image fun z => z.1*D+D+z.2
  let U := (E ∪ blocks B D) \ T
  have sub : S.image f ⊆ (U ∪ E.image f) ∪ (L ∪ R) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_union.mp (includeS hx) with early|late
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x,early,rfl⟩))
    obtain ⟨⟨b,r⟩,mem,he⟩ := Finset.mem_image.mp late
    obtain ⟨hb,hr⟩ := Finset.mem_product.mp mem
    have dr : r < D := Finset.mem_range.mp hr
    change b*D+r=x at he
    obtain ⟨up,dn⟩ := move x hx
    by_cases lo : f x < b*D
    · apply Finset.mem_union_right
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(b,b*D-f x-1),Finset.mem_product.mpr
        ⟨hb,Finset.mem_range.mpr (by change b*D-f x-1 < h;omega)⟩,?_⟩
      change b*D-(b*D-f x-1+1)=f x
      omega
    by_cases hi : b*D+D ≤ f x
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(b,f x-(b*D+D)),Finset.mem_product.mpr
        ⟨hb,Finset.mem_range.mpr (by change f x-(b*D+D) < h;omega)⟩,?_⟩
      change b*D+D+(f x-(b*D+D))=f x
      omega
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_union_right _ ?_,avoid x hx⟩
    refine Finset.mem_image.mpr ⟨(b,f x-b*D),Finset.mem_product.mpr
      ⟨hb,Finset.mem_range.mpr (by change f x-b*D < D;omega)⟩,?_⟩
    change b*D+(f x-b*D)=f x
    omega
  have left : L.card ≤ B.card*h := Finset.card_image_le.trans
    (by unfold pairs;rw [Finset.card_product,Finset.card_range])
  have right : R.card ≤ B.card*h := Finset.card_image_le.trans
    (by unfold pairs;rw [Finset.card_product,Finset.card_range])
  rw [←Finset.card_image_of_injOn inj]
  have bnd := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
      ((Finset.card_union_le _ _).trans (Nat.add_le_add left right))))
  change (S.image f).card ≤ U.card+E.card+2*(B.card*h)
  omega

/-- Uniform bound at every integer cutoff. S may be any collection of
attained values moved to distinct missing values within distance h. -/
theorem small_moves {a : ℕ → ℕ} (ha : IsLexEarliest a) (K : ℕ) :
    ∃ C : ℕ, ∀ (X h : ℕ) (f : ℕ → ℕ) (S : Finset ℕ),
      (∀ x ∈ S, x < X ∧ ∃ i, a i=x) → Set.InjOn f S →
      (∀ x ∈ S, f x ≤ x+h ∧ x ≤ f x+h) →
      (∀ x ∈ S, ∀ i, a i ≠ f x) →
      K*S.card ≤ X+C*(h+1) := by
  obtain ⟨k,_,M,_,ap⟩ := finite_approx ha (10*K) 0
  let b := 10^k
  let C := K*(12+2*b)
  refine ⟨C,?_⟩
  intro X h f S mem inj mv miss
  have sx : S.card ≤ X := by
    have sub : S ⊆ Finset.range X := fun _ hx => Finset.mem_range.mpr (mem _ hx).1
    exact (Finset.card_le_card sub).trans (Finset.card_range X).le
  by_cases tiny : X ≤ b
  · have h1 : K*S.card ≤ C := Nat.mul_le_mul_left K (by omega)
    exact h1.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos h)).trans (Nat.le_add_left _ _))
  let n := Nat.log 10 X
  have px : 0 < X := lt_of_le_of_lt (Nat.zero_le b) (lt_of_not_ge tiny)
  have spec : 10^n ≤ X ∧ X < 10^(n+1) :=
    (Nat.log_eq_iff (.inr ⟨by decide,px.ne'⟩)).mp rfl
  have kn : k ≤ n+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp
    exact ((lt_of_not_ge tiny).le).trans spec.2.le
  obtain ⟨inc,err⟩ := ap (n+1) kn
  have sub : S ⊆ termsBelow a (n+1) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((mem x hx).1.trans spec.2),(mem x hx).2⟩
  have esc (x : ℕ) (hx : x ∈ S) : f x ∉ termsBelow a (n+1) := by
    intro bad
    obtain ⟨_,i,e⟩ := Finset.mem_filter.mp bad
    exact miss x hx i e
  let loss := (cover a M k (n+1) \ termsBelow a (n+1)).card
  have small : K*loss ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
    rw [←Nat.mul_assoc]
    exact err.trans (by rw [pow_succ'];exact Nat.mul_le_mul_left _ spec.1)
  have bnd : S.card ≤ loss + (seed a).card + 2*((sample a M k).card*h) :=
    crossing_bound (B:=sample a M k) (E:=seed a) (D:=10^(n+1-k)) (sub.trans inc) inj mv esc
  have cols : (sample a M k).card ≤ b :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have outer : S.card ≤ loss+(12+2*b)*(h+1) := by
    have h1 := seed_bound a
    have h2 := Nat.mul_le_mul_right h cols
    nlinarith only [bnd,h1,h2,Nat.zero_le b,Nat.zero_le h]
  calc
    K*S.card ≤ K*(loss+(12+2*b)*(h+1)) := Nat.mul_le_mul_left _ outer
    _ = K*loss+C*(h+1) := by unfold C;ring
    _ ≤ X+C*(h+1) := Nat.add_le_add_right small _

/-- In particular a shift, possibly depending on X, can take only a
small fraction of [0,X) from the range to its complement. -/
theorem shift_stability {a : ℕ → ℕ} (ha : IsLexEarliest a) (K : ℕ) :
    ∃ C : ℕ, ∀ X h : ℕ, C*(h+1) ≤ X →
      K * ((Finset.range X).filter fun x => (∃ i, a i=x) ∧ ∀ i, a i ≠ x+h).card ≤ X := by
  obtain ⟨C,hC⟩ := small_moves ha (2*K)
  refine ⟨C,?_⟩
  intro X h le
  let S := (Finset.range X).filter fun x => (∃ i, a i=x) ∧ ∀ i, a i ≠ x+h
  have inj : Set.InjOn (fun x => x+h) S := fun _ _ _ _ eq => Nat.add_right_cancel eq
  have g := hC X h (fun x => x+h) S (fun x hx => by
    obtain ⟨l,p,_⟩ := Finset.mem_filter.mp hx
    exact ⟨Finset.mem_range.mp l,p⟩) inj (fun x _ => ⟨le_rfl,by omega⟩)
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  change K*S.card ≤ X
  rw [Nat.mul_assoc] at g
  omega

end Sum301.BlockApproximation
