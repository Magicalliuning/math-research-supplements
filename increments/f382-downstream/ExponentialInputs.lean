import F382.UpstreamExp

/-! Types from the two OpenAI solution declarations (0a7d702ba75d),
written with explicit parameters in place of named theorem binders. -/
namespace Interface

def schanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (_hz : LinearIndependent ℚ z),
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range z ∪ Set.range (Complex.exp ∘ z)))

def four_exponentials_conjecture : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (_h1 : LinearIndependent ℚ x) (_h2 : LinearIndependent ℚ y),
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

theorem schanuel_matches : schanuel ↔ F382.Upstream.SchanuelStatement := Iff.rfl
theorem four_matches :
    four_exponentials_conjecture ↔ F382.Upstream.FourExponentialsStatement := Iff.rfl

#print axioms schanuel_matches
#print axioms four_matches
end Interface
