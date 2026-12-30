import AnchorTransfer
import PrimePowerTransfer

/-!
# Two adjacent ranks and their modular analogue

Only the larger members have to use the distinguished point.
The smaller ones may contain it or avoid it freely.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d r p e : ℕ} {x : α}

theorem uniform_coherent (hdr : d ≤ r) (h : ∀ A ∈ F, A.card = r) :
    Coherent d F (fun S => (((r-S.card).choose (d-S.card)) : ℚ)) := by
  apply coherent_of_counts (fun s => (((r-s).choose (d-s)) : ℚ))
  · intro s _
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  · simp
  intro A ha s _
  rw [h A ha]

variable [Fintype α]

theorem adjacent_shadow (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (h : ∀ A ∈ F, A.card = r ∨ (A.card = r+1 ∧ x ∈ A)) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hx : x ∈ usedPoints F
  · let f := fun A : Finset α => if A.card = r then A else A.erase x
    have hf : ∀ A ∈ F, f A = A ∨ f A = A.erase x := by
      intro A _
      unfold f
      split <;> simp
    have hr : ∀ B ∈ F.image f, B.card = r := by
      intro B hb
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
      rcases h A ha with he | ⟨he,hxa⟩
      · simp [f,he]
      simp [f,he,card_erase_of_mem hxa]
    have hdr : d ≤ r := by
      obtain ⟨A,ha⟩ := hne
      have := hl A ha
      rcases h A ha with he | ⟨he,_⟩ <;> omega
    exact (auxiliary_image d x f hf).classify (uniform_coherent hdr hr) hd hx hac hv hl
  exact uniform_shadow hd hne hac hv hl (r := r) (fun A ha =>
    (h A ha).resolve_right (fun hh => hx (in_used ha hh.2)))

theorem edited_prime_power_shadow (hp : p.Prime) (hd : 1 ≤ d) (hde : d < p^e)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (h : ∀ A ∈ F, A.card % (p^e) = d ∨
      (x ∈ A ∧ (A.card - 1) % (p^e) = d)) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hx : x ∈ usedPoints F
  · let _ : Fact p.Prime := ⟨hp⟩
    let f := fun A : Finset α => if A.card % (p^e) = d then A else A.erase x
    have hf : ∀ A ∈ F, f A = A ∨ f A = A.erase x := by
      intro A _
      unfold f
      split <;> simp
    have hr : ∀ B ∈ F.image f, B.card % (p^e) = d := by
      intro B hb
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
      unfold f
      split
      · assumption
      next hn =>
        obtain ⟨hxa,he⟩ := (h A ha).resolve_left hn
        rwa [card_erase_of_mem hxa]
    have hc := (prime_power_transfer hde hr).coherent
    exact (auxiliary_image d x f hf).classify hc hd hx hac hv hl
  exact prime_power_shadow hp hd hde hne hac hv hl (fun A ha =>
    (h A ha).resolve_right (fun hh => hx (in_used ha hh.1)))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.adjacent_shadow
#print axioms VCShadow.FieldProof.edited_prime_power_shadow
