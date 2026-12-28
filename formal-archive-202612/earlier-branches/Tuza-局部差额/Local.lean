import Mathlib.Tactic

/- Finite-resource implications used in local.md. The integral flow,
graph constructions and existence of the extremizers are written inputs. -/
namespace TuzaLocal
open Finset
variable {V : Type}

/-- If every assigned slot forces the whole label neighbourhood,
membership of a label in the local part is equivalent to slot membership. -/
theorem slot_iff (R N : Finset V) (slot : V) (used : slot ∈ N)
    (closed : slot ∈ R → N ⊆ R) : N ⊆ R ↔ slot ∈ R :=
  ⟨fun h => h used, closed⟩

variable [DecidableEq V]

/-- A key in every old member forces a union to retain a member
only if one side already retains it. -/
theorem whole_union (R S P : Finset V) (key : V) (hk : key ∈ P)
    (hr : key ∈ R → P ⊆ R) (hs : key ∈ S → P ⊆ S) :
    P ⊆ R ∪ S ↔ P ⊆ R ∨ P ⊆ S := by
  constructor
  · intro h
    rcases mem_union.mp (h hk) with h1 | h2
    · exact Or.inl (hr h1)
    · exact Or.inr (hs h2)
  · intro h x hx
    rcases h with h1 | h2
    · exact mem_union_left _ (h1 hx)
    · exact mem_union_right _ (h2 hx)

/-- Transfer of an actual local cover. O is the set of resources
owned by frozen members, P pays for the partial members. -/
theorem extend_cover (fam : Finset (Finset V)) (pay : Finset V → V)
    (C X A R O P Q : Finset V)
    (lab : ∀ t ∈ fam, pay t ∈ C ∧ pay t ∈ t)
    (inside : ∀ t ∈ fam, pay t ∈ X → ∀ e ∈ t, e ∈ A → e ∈ R)
    (owned : O ⊆ A) (partialPay : ∀ e ∈ R, e ∈ O → e ∈ P)
    (residual : ∀ t ∈ fam, (∀ e ∈ t, e ∉ O) → ∃ e ∈ t, e ∈ Q) :
    ∀ t ∈ fam, ∃ e ∈ t, e ∈ ((C \ X) ∪ P) ∪ Q := by
  intro t ht
  by_cases h : pay t ∈ X
  · by_cases ho : ∃ e ∈ t, e ∈ O
    · obtain ⟨e, he, heo⟩ := ho
      have hp := partialPay e (inside t ht h e he (owned heo)) heo
      exact ⟨e, he, mem_union_left _ (mem_union_right _ hp)⟩
    · obtain ⟨e, he, hq⟩ := residual t ht (fun e he heo => ho ⟨e, he, heo⟩)
      exact ⟨e, he, mem_union_right _ hq⟩
  · obtain ⟨hc, ht'⟩ := lab t ht
    exact ⟨pay t, ht', mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hc, h⟩))⟩

/-- A page missing both fixed payments has no frozen spoke. -/
theorem survives (page A C X R O P : Finset V)
    (seed : ∀ e ∈ page, e ∈ A → e ∉ C → e ∈ R)
    (paid : ∀ e ∈ X, e ∈ A → e ∈ R)
    (owned : O ⊆ A) (partialPay : ∀ e ∈ R, e ∈ O → e ∈ P)
    (miss : ∀ e ∈ page, e ∉ (C \ X) ∪ P) :
    ∀ e ∈ page, e ∉ O := by
  intro e he ho
  have ha := owned ho
  have hr : e ∈ R := by
    by_cases hc : e ∈ C
    · by_cases hx : e ∈ X
      · exact paid e hx ha
      · exact False.elim (miss e he (mem_union_left _ (mem_sdiff.mpr ⟨hc,hx⟩)))
    · exact seed e he ha hc
  exact miss e he (mem_union_right _ (partialPay e hr ho))

theorem transfer_cost (t m c p x q h : ℕ)
    (tight : c = h*t) (cut : x = p+h*m) (part : x ≤ c)
    (upper : q ≤ h*m) (lower : c ≤ c-x+p+q) :
    q = h*m ∧ c-x+p+h*m = h*t := by omega

theorem books (t m q b n : ℕ) (sub : m ≤ t)
    (lower : 2*t+3 ≤ 2*(t-m)+q+(3-b))
    (upper : q ≤ 2*m+b) (three : b ≤ 3)
    (proper : q ≤ 2*n) (pack : n+(t-m) ≤ t+1) :
    q = 2*m+b ∧ b ≤ 2 ∧ (0 < b → n = m+1) := by omega

theorem local_gap (m a r s N U p b : ℤ)
    (pack : 2*m = 2*a+N-U)
    (cover : 2*m+b ≤ 2*r-s+N-(U-p)) :
    2*(r-a)+p ≥ s+b := by omega

theorem crossing (d d₁ d₂ p s g₁ g₂ g : ℤ)
    (gap : 2*d+p ≥ s+2) (components : d = g₁+g₂+g)
    (leftBound : g₁ ≤ d₁) (rightBound : g₂ ≤ d₂)
    (threshold : s+2 > p+2*d₁+2*d₂) :
    g ≥ (s+3-p)/2-d₁-d₂ ∧ g > 0 := by omega

/-- Distinct representatives for the two lists of shared free resources. -/
theorem two_free (L R : Finset V) (hl : L.Nonempty) (hr : R.Nonempty)
    (pair : 2 ≤ (L ∪ R).card) : ∃ x ∈ L, ∃ y ∈ R, x ≠ y := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  by_contra bad
  have same : ∀ x ∈ L, ∀ y ∈ R, x = y := by
    intro x hx y hy
    by_contra ne
    exact bad ⟨x, hx, y, hy, ne⟩
  have sub : L ∪ R ⊆ ({a} : Finset V) := by
    intro x hx
    apply mem_singleton.mpr
    rcases mem_union.mp hx with h | h
    · exact (same x h b hb).trans (same a ha b hb).symm
    · exact (same a ha x h).symm
  have upper := card_le_card sub
  rw [card_singleton] at upper
  omega

/-- Use increasing vertex labels, coding undirected edges in sorted order. -/
def tri (a b c : ℕ) : Finset (ℕ × ℕ) := {(a,b), (a,c), (b,c)}

theorem clique_template :
    (tri 0 3 4 ∩ tri 1 2 3 = ∅) ∧
    ((tri 0 3 4 ∪ tri 1 2 3) ∩ {(0,1),(0,2)} = ∅) := by decide

#print axioms clique_template
#print axioms slot_iff
#print axioms whole_union
#print axioms extend_cover
#print axioms survives
#print axioms transfer_cost
#print axioms books
#print axioms local_gap
#print axioms crossing
#print axioms two_free
end TuzaLocal
