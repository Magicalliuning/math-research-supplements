import Mathlib

namespace Erdos66PrimeSeams

open Finset

/-- A horizontal carry moves the coefficient for the padded cell by one. -/
def copies (s m : ℤ) : ℤ := max 0 (min (m+1) (2*s-1-m))

theorem copies_step (s m : ℤ) : |copies s (m+1)-copies s m| ≤ 1 := by
  unfold copies
  rw [abs_le]
  omega

theorem copies_fold (s m : ℤ) (hm : 0 ≤ m) (hms : m < s) :
    copies s m + copies s (m+s) = s := by
  unfold copies
  omega

/-- The small reduced slope labels are injective, even when tested in another
prime field. Only the two cross-products need to fit below the modulus. -/
theorem slope_injective {p a b d e : ℕ} (ha : a.Coprime d) (hb : b.Coprime e)
    (hd : 0 < d) (h₁ : a*e < p) (h₂ : b*d < p)
    (eqv : a*e ≡ b*d [MOD p]) : a=b ∧ d=e := by
  have eq' : a*e = b*d := eqv.eq_of_lt_of_lt h₁ h₂
  have de : d ∣ e := by
    apply ha.symm.dvd_of_dvd_mul_left
    exact ⟨b, by rw [eq', Nat.mul_comm]⟩
  have ed : e ∣ d := by
    apply hb.symm.dvd_of_dvd_mul_left
    exact ⟨a, by rw [← eq', Nat.mul_comm]⟩
  obtain rfl := Nat.dvd_antisymm de ed
  exact ⟨Nat.eq_of_mul_eq_mul_right hd eq', rfl⟩

/-- Opposite parabolic arcs move by opposite integer increments when their
linear terms agree in the two respective residue rings. -/
theorem matched_steps (p r a b d l j u : ℤ)
    (hp : 2*d*a ≡ l [ZMOD p]) (hr : 2*d*b ≡ -l [ZMOD r]) :
    u*(a+d*j)^2 ≡ u*a^2 + u*(l*j+d^2*j^2) [ZMOD p] ∧
    -u*(b-d*j)^2 ≡ -u*b^2 - u*(l*j+d^2*j^2) [ZMOD r] := by
  constructor
  · convert ((hp.mul_right j).add_left (a^2+d^2*j^2)).mul_left u using 1 <;> ring
  · convert ((hr.mul_right j).add_left (-b^2-d^2*j^2)).mul_left u using 1 <;> ring

/-- Disjoint pairs assigned to few targets force endpoints to be edited. -/
theorem matching_loss {α β γ τ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq τ]
    (M : Finset α) (T : Finset τ) (left : α → β) (right : α → γ) (target : α → τ)
    (lostL : Finset β) (lostR : Finset γ) (cap : ℕ)
    (il : Set.InjOn left M) (ir : Set.InjOn right M) (cover : ∀ i ∈ M, target i ∈ T)
    (bound : ∀ t ∈ T, (M.filter fun i ↦ target i=t ∧ left i ∉ lostL ∧ right i ∉ lostR).card ≤ cap) :
    M.card ≤ lostL.card + lostR.card + T.card*cap := by
  classical
  let L := M.filter fun i ↦ left i ∈ lostL
  let R := M.filter fun i ↦ right i ∈ lostR
  let U := M.filter fun i ↦ left i ∉ lostL ∧ right i ∉ lostR
  have hl : L.card ≤ lostL.card := card_le_card_of_injOn left (fun _ h ↦ (mem_filter.mp h).2)
    (il.mono (fun _ h ↦ (mem_filter.mp h).1))
  have hr : R.card ≤ lostR.card := card_le_card_of_injOn right (fun _ h ↦ (mem_filter.mp h).2)
    (ir.mono (fun _ h ↦ (mem_filter.mp h).1))
  have hu : U.card ≤ T.card*cap := by
    calc
      U.card = ∑ t ∈ T, (U.filter fun i ↦ target i=t).card :=
        card_eq_sum_card_fiberwise (fun i hi ↦ cover i (mem_filter.mp hi).1)
      _ ≤ ∑ _t ∈ T, cap := sum_le_sum (fun t ht ↦ by
        simpa [U,filter_filter, and_comm, and_left_comm, and_assoc] using bound t ht)
      _ = _ := by simp
  have inc : M ⊆ L ∪ R ∪ U := by intro i hi; simp [L,R,U,hi]; tauto
  have := (card_le_card inc).trans (card_union_le _ _)
  have := card_union_le L R
  omega

/-- Eliminating the common translate of a parabolic pencil gives the
quadratic compatibility condition used by the four-point test. -/
theorem translated_pencil {F : Type*} [Field F] (a t j x y u v : F) :
    (t+j)*(y-v) = a*(x-u)^2 ↔
    a*x^2 + (-2*a*u)*x + (a*u^2+t*v) + j*v = (t+j)*y := by
  constructor <;> intro h <;> linear_combination -h

/-- The only quadratic exceptional parameter in the four-point interpolation
is the root of a linear equation with slope four times the quadratic term. -/
theorem pencil_eliminant {F : Type*} [Field F] (v t a b c d e f : F) :
    4*(a-v*d)*(c-v*f-t*v)-(b-v*e)^2 =
      (4*d*(f+t)-e^2)*v^2 + (-4*a*(f+t)-4*d*c+2*b*e)*v + (4*a*c-b^2) := by
  ring

/-- A family of nonzero bad polynomials cannot exhaust the shear parameters
when its total degree is smaller than the search set. -/
theorem choose_shear {F ι : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (J : Finset ι) (P : ι → Polynomial F)
    (ne : ∀ i ∈ J, P i ≠ 0) (small : ∑ i ∈ J, (P i).natDegree < S.card) :
    ∃ z ∈ S, ∀ i ∈ J, (P i).eval z ≠ 0 := by
  classical
  by_contra! fail
  have cover : S ⊆ J.biUnion (fun i ↦ S.filter (fun z ↦ (P i).eval z = 0)) := by
    intro z hz
    obtain ⟨i,hi,he⟩ := fail z hz
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hz,he⟩⟩
  have card_le (i : ι) (hi : i ∈ J) :
      (S.filter fun z ↦ (P i).eval z = 0).card ≤ (P i).natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro z hz
    exact (Polynomial.mem_roots (ne i hi)).mpr (mem_filter.mp hz).2
  exact (not_le.mpr small) (((card_le_card cover).trans card_biUnion_le).trans
    (sum_le_sum card_le))

end Erdos66PrimeSeams

#print axioms Erdos66PrimeSeams.copies_step
#print axioms Erdos66PrimeSeams.copies_fold
#print axioms Erdos66PrimeSeams.slope_injective
#print axioms Erdos66PrimeSeams.matched_steps
#print axioms Erdos66PrimeSeams.matching_loss
#print axioms Erdos66PrimeSeams.translated_pencil
#print axioms Erdos66PrimeSeams.pencil_eliminant
#print axioms Erdos66PrimeSeams.choose_shear
