import Multipartite

/-! Parity of a fan weight is parity of the number of blocks it meets.
Compare two tests that differ by a single old vertex. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Colors Stars Multi
open scoped Classical
variable {n a q : ℕ}

theorem parity (g : Fin n → Fin q) (S : Finset (Fin n)) :
    weight (Setoid.ker g) S ≡ (S.image g).card [MOD 2] := by
  have hi (i : Fin q) :
      (2:ℕ)^(S.filter (fun x => g x=i)).card + (if i ∈ S.image g then 1 else 0)
        ≡ 1 [MOD 2] := by
    split
    next h =>
      obtain ⟨x,hx,hh⟩ := mem_image.mp h
      have hp : 0 < (S.filter (fun x => g x=i)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hh⟩⟩
      have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self (2:ℕ) hp.ne')
      exact h0.add_right 1
    next hn =>
      have he : S.filter (fun x => g x=i) = ∅ :=
        filter_eq_empty_iff.mpr fun x hx h => hn (mem_image.mpr ⟨x,hx,h⟩)
      simp [he,Nat.ModEq]
  have hu := sum_mod univ hi
  rw [sum_add_distrib,collapse,sum_boole,Nat.cast_id,show univ.filter (fun i => i ∈ S.image g)
    = S.image g by ext i;simp,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hu
  unfold Nat.ModEq at *
  omega

theorem odd_support (g : Fin n → Fin q) (S : Finset (Fin n)) :
    Odd (weight (Setoid.ker g) S) ↔ Odd (S.image g).card := by
  rw [Nat.odd_iff,Nat.odd_iff,show weight (Setoid.ker g) S % 2 = (S.image g).card % 2 from parity g S]

noncomputable def color (p : Partition n) (x : Fin n) := (Quotient.mk p x).out

theorem ker_color (p : Partition n) : Setoid.ker (color p) = p := by
  apply Setoid.ext
  intro x y
  change (Quotient.mk p x).out = (Quotient.mk p y).out ↔ p.r x y
  refine ⟨fun he => Quotient.exact ?_,fun he => congrArg Quotient.out (Quotient.sound he)⟩
  have hh := congrArg (Quotient.mk p) he
  simpa only [Quotient.out_eq] using hh

lemma image_insert_odd (x : Fin n) (S : Finset (Fin n)) (g : Fin n → Fin q)
    (hi : Odd ((insert x S).image g).card) :
    g x ∈ S.image g ↔ Odd (S.image g).card := by
  rw [image_insert] at hi
  by_cases h : g x ∈ S.image g
  · rw [insert_eq_of_mem h] at hi
    exact iff_of_true h hi
  rw [card_insert_of_notMem h,Nat.odd_iff] at hi
  rw [Nat.odd_iff]
  exact iff_of_false h (by omega)

#print axioms parity
#print axioms odd_support
#print axioms ker_color
end OMA.S_half_connected_spanning_subgraphs.Tests
