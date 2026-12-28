import Mathlib.Tactic

/- Algebraic and local combinatorial parts of the marked construction.
The ordered triples below are sorted by type, with one index per point. -/
namespace Isolation

variable {α : Type*} [DecidableEq α]

def same (x y z : α) : Bool := decide (x = y ∧ y = z)

-- Colour true is red. This is the R,B,G rule, with a bit of G as tie-breaker.
def mixed (r b g : α) (bit : Bool) : Bool :=
  if r = g ∧ b ≠ g then false else
  if b = g ∧ r ≠ g then true else bit

theorem reversal (r b g : α) (bit : Bool) :
    mixed b r g (!bit) = !(mixed r b g bit) := by
  unfold mixed
  split_ifs <;> simp_all

theorem no_both (r b g h : α) (bit : Bool)
    (rr : same r g h = true) (bb : same b g h = false)
    (rb : mixed r b g bit = true) : False := by
  simp [same] at rr bb
  obtain ⟨rfl, rfl⟩ := rr
  simp_all [mixed]

theorem uniform_index {ι : Type*} (z : ι → α) (R G : ι → Prop)
    (r s t : ι) (hr : R r) (hs : G s) (ht : G t) (hne : s ≠ t)
    (cover : ∀ x, R x ∨ G x)
    (test : ∀ x y w, R x → G y → G w → y ≠ w → same (z x) (z y) (z w) = true) :
    ∀ x, z x = z s := by
  have eqs (x y w : ι) (hx : R x) (hy : G y) (hw : G w) (h : y ≠ w) :
      z x = z y ∧ z y = z w := by simpa [same] using test x y w hx hy hw h
  intro x
  rcases cover x with hx | hx
  · exact (eqs x s t hx hs ht hne).1
  · by_cases h : x = s
    · rw [h]
    · exact (eqs r x s hr hx hs h).2

-- If there are distinct background identities, no red (q-1)-set can be
-- taken solely in G. A red q-set avoiding the high-marker tail is regular.
theorem counts (q r b g : ℕ) (hq : 6 ≤ q) (total : r + b + g = q)
    (twoB : 2 ≤ b → b = q) (mix : 0 < r → 0 < b → 2 ≤ g → False)
    (base : g < q-1) (low : r < q-2) (other : b < q) :
    2 ≤ r ∧ b = 0 ∧ 3 ≤ g := by
  have hb : b ≤ 1 := by
    by_contra! h
    exact (ne_of_lt other) (twoB h)
  have hr : 0 < r := by omega
  have hg : 2 ≤ g := by omega
  have hz : b = 0 := Nat.eq_zero_of_not_pos (fun hp => mix hr hp hg)
  omega

-- Every red q-subset of a union of good red sources containing at most
-- one background point must use two red markers from distinct sources.
theorem two_sources {ι κ : Type*} [DecidableEq κ] (S : Finset ι)
    (f : ι → κ) (q : ℕ) (hq : 6 ≤ q) (big : q-1 ≤ S.card)
    (cap : ∀ j, (S.filter (fun i => f i = j)).card ≤ q-3) :
    ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y := by
  by_contra! h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have eq : S.filter (fun i => f i = f x) = S := by
    exact Finset.filter_eq_self.mpr fun i hi => h i hi x hx
  have bound := cap (f x)
  rw [eq] at bound
  omega

theorem powers (q : ℕ) (hq : 6 ≤ q) :
    q * (q-3) + (q-1) = q^2 - 2*q - 1 ∧
    q * (q-2) = q * (q-3) + (q-1) + 1 := by
  have h : q = q-3+3 := by omega
  generalize q-3 = x at h ⊢
  subst q
  rw [show x+3-1=x+2 by omega, show x+3-2=x+1 by omega]
  constructor
  · rw [Nat.sub_sub, eq_comm, Nat.sub_eq_iff_eq_add (by nlinarith)]
    ring
  · ring

theorem collision (p V M D : ℝ) (hD : 1 ≤ D) (hp : 1 ≤ 16*p*V)
    (hM : (D*V)^2 ≤ M) :
    D^2 ≤ 256*M*p^2 := by
  calc
    _ ≤ (D*(16*p*V))^2 := by
        have h : 0 ≤ D := by linarith
        gcongr
        exact le_mul_of_one_le_right h hp
    _ = 256 * (D*V)^2 * p^2 := by ring
    _ ≤ _ := by gcongr

#print axioms reversal
#print axioms no_both
#print axioms uniform_index
#print axioms counts
#print axioms two_sources
#print axioms powers
#print axioms collision
end Isolation
