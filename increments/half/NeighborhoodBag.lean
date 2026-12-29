import StarFormula

/-! Exact integer multiplicities of independent neighborhoods. They can
be compressed and then realized again by distinct vertices of a finite
simple graph. No inequality relaxation of the integer counts is used. -/
namespace OMA.S_half_connected_spanning_subgraphs.Bags
open SimpleGraph Finset Stars Colors
open scoped Classical
variable {n k : ℕ}

abbrev Bag (n : ℕ) := Finset (Fin n) → ℕ

def freq (T : Fans n k) : Bag n :=
  fun S => (univ.filter (fun i => T i=S)).card

def count (u : Bag n) := ∑ S, u S

def edges (u : Bag n) := ∑ S, u S*S.card

def Allowed (A : Finset (Fin n) → Prop) (u : Bag n) :=
  ∀ S, u S ≠ 0 → A S

theorem aggregate (T : Fans n k) (f : Finset (Fin n) → ℕ) :
    ∑ i, f (T i) = ∑ S, freq T S * f S := by
  symm
  simpa only [freq,sum_const,smul_eq_mul] using sum_fiberwise' univ T f

theorem aggregate_prod {R : Type} [CommMonoid R] (T : Fans n k) (f : Finset (Fin n) → R) :
    ∏ i, f (T i) = ∏ S, f S ^ freq T S := by
  symm
  simpa only [freq,prod_const] using prod_fiberwise' univ T f

theorem count_freq (T : Fans n k) : count (freq T)=k := by
  simpa [count] using (aggregate T (fun _ => 1)).symm

theorem allowed_freq (T : Fans n k) (A : Finset (Fin n) → Prop) :
    Allowed A (freq T) ↔ ∀ i, A (T i) := by
  constructor
  · intro h i
    apply h
    unfold freq
    apply Nat.ne_of_gt
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  intro h S hs
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hs)
  rw [← (mem_filter.mp hi).2]
  exact h i

/-- Each occurrence is a new vertex. The sum index exists even for
the zero bag. -/
theorem realize (u : Bag n) (hu : count u=k) : ∃ T : Fans n k, freq T=u := by
  let e : Fin k ≃ (Σ S : Finset (Fin n), Fin (u S)) :=
    Fintype.equivOfCardEq (by simp [← hu,count])
  let T := fun i => (e i).1
  have formula (f : Finset (Fin n) → ℕ) : ∑ i, f (T i) = ∑ S, u S*f S := by
    have he := Equiv.sum_comp e (fun p => f p.1)
    rw [Fintype.sum_sigma] at he
    simpa only [T,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using he
  refine ⟨T,?_⟩
  funext S
  have h := formula (fun U => if U=S then 1 else 0)
  simpa only [freq,sum_boole,Nat.cast_id,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true] using h

noncomputable def score (G : SimpleGraph (Fin n)) (u : Bag n) : ℤ :=
  ∑ p : Partition n, (-1:ℤ)^(blocks p-1) * (blocks p-1).factorial * 2^internal G p *
    ∏ S, (weight p S:ℤ)^u S

theorem count_value (o : Fin n) (G : SimpleGraph (Fin n)) (T : Fans n k) :
    (connectingCount (Stars.attach G T):ℤ) = score G (freq T) := by
  rw [formula o]
  apply sum_congr rfl
  intro p _
  unfold term
  rw [aggregate_prod T (fun S => (weight p S:ℤ))]

theorem size_value (G : SimpleGraph (Fin n)) (T : Fans n k) :
    (Stars.attach G T).edgeSet.ncard = G.edgeSet.ncard + edges (freq T) := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  dsimp only
  rw [total,prod_pow_eq_pow_sum,aggregate T Finset.card,pow_add]
  rfl

#print axioms aggregate
#print axioms aggregate_prod
#print axioms count_freq
#print axioms realize
#print axioms count_value
#print axioms size_value
end OMA.S_half_connected_spanning_subgraphs.Bags
