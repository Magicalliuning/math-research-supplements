import CompareParts
import Mathlib.Data.Nat.GCD.BigOperators

/-! Add K distinct new vertices of each test type, and arbitrary
further independent vertices. Only the natural partition contributes
modulo 2^K, independently of the number of colors. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi
open scoped Classical
variable {n a b k K : ℕ} {c : Fin n → Fin a} {f : Fin a → Fin n}

abbrev Slots (n K k : ℕ) := ((Fin n × Bool) × Fin K) ⊕ Fin k

noncomputable def number (n K k : ℕ) : Slots n K k ≃ Fin (n*2*K+k) :=
  Fintype.equivFinOfCardEq (by simp [Slots])

def atSlot (c : Fin n → Fin a) (f : Fin a → Fin n) (T : Fans n k)
    (u : Slots n K k) : Finset (Fin n) :=
  Sum.elim (fun z => probe c f z.1.1 z.1.2) T u

noncomputable def batch (K : ℕ) (c : Fin n → Fin a) (f : Fin a → Fin n) (T : Fans n k) :
    Fans n (n*2*K+k) := fun i => atSlot c f T ((number n K k).symm i)

noncomputable def testProduct (c : Fin n → Fin a) (f : Fin a → Fin n)
    (p : Partition n) : ℕ :=
  ∏ z : Fin n × Bool, weight p (probe c f z.1 z.2)

theorem batch_prod {R : Type} [CommMonoid R] (K : ℕ) (c : Fin n → Fin a)
    (f : Fin a → Fin n) (T : Fans n k) (w : Finset (Fin n) → R) :
    (∏ i, w (batch K c f T i)) =
    (∏ z : Fin n × Bool, w (probe c f z.1 z.2))^K * ∏ i, w (T i) := by
  have hh := Equiv.prod_comp (number n K k).symm
    (fun z : Slots n K k => w (atSlot c f T z))
  unfold batch
  rw [hh,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [atSlot,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,
    prod_pow]

lemma odd_tests (hf : Function.RightInverse f c) (ha : Odd a) :
    (testProduct c f (Setoid.ker c)).Coprime 2 := by
  exact Nat.coprime_prod_left_iff.mpr fun _ _ =>
    Nat.coprime_two_right.mpr (accepted hf ha _ _)

lemma bad_product {p : Partition n} (x : Fin n) (j : Bool)
    (he : 2 ∣ weight p (probe c f x j)) :
    2 ∣ testProduct c f p :=
  he.trans (Finset.dvd_prod_of_mem (fun z : Fin n × Bool => weight p (probe c f z.1 z.2))
    (mem_univ (x,j)))

lemma batch_even (p : Partition n) (T : Fans n k) (h : 2 ∣ testProduct c f p) :
    (2:ℤ)^K ∣ ∏ i, (weight p (batch K c f T i) : ℤ) := by
  have hv : 2^K ∣ ∏ i, weight p (batch K c f T i) := by
    rw [batch_prod K c f T (weight p)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h K) _
  exact_mod_cast hv

lemma other_term (h : Wide c b) (hf : Function.RightInverse f c) (hb : 2*K ≤ b)
    (p : Partition n) (hn : p ≠ Setoid.ker c) (T : Fans n k) :
    (2:ℤ)^K ∣ term (graph c) (batch K c f T) p := by
  rcases rejected h hf hb p hn with e|⟨x,j,he⟩
  · exact (pow_dvd_pow (2:ℤ) (le_trans e (Nat.le_add_left _ (cost (blocks p-1))))).trans
      (term_cost (graph c) (batch K c f T) p)
  exact dvd_mul_of_dvd_right (batch_even p T (bad_product x j he)) _

theorem isolated (r : Fin n) (h : Wide c b) (hf : Function.RightInverse f c) (hb : 2*K ≤ b)
    (T : Fans n k) :
    (connectingCount (Stars.attach (graph c) (batch K c f T)):ℤ) ≡
      (-1:ℤ)^(a-1) * (a-1).factorial *
        ((testProduct c f (Setoid.ker c):ℤ)^K *
         (∏ i, (weight (Setoid.ker c) (T i):ℤ))) [ZMOD (2:ℤ)^K] := by
  have he : term (graph c) (batch K c f T) (Setoid.ker c) =
      (-1:ℤ)^(a-1) * (a-1).factorial *
        ((testProduct c f (Setoid.ker c):ℤ)^K *
         (∏ i, (weight (Setoid.ker c) (T i):ℤ))) := by
    unfold term testProduct
    rw [ker_size (show Function.Surjective c from hf.surjective),ker_edges,pow_zero,mul_one,
      Nat.cast_prod,batch_prod _ _ _ _ (fun S => (weight (Setoid.ker c) S:ℤ))]
  rw [formula r,← he,← Finset.add_sum_erase univ _ (mem_univ (Setoid.ker c)),
    Int.add_modEq_left_iff]
  exact Finset.dvd_sum fun p hp => other_term h hf hb _ (mem_erase.mp hp).1 T

theorem three (r : Fin n) {c : Fin n → Fin 3} {f : Fin 3 → Fin n}
    (h : Wide c b) (hf : Function.RightInverse f c) (hb : 2*K ≤ b) (T : Fans n k) :
    connectingCount (Stars.attach (graph c) (batch K c f T)) ≡
      2 * ((testProduct c f (Setoid.ker c))^K * (∏ i, weight (Setoid.ker c) (T i)))
      [MOD 2^K] := by
  apply Int.natCast_modEq_iff.mp
  push_cast
  have hh := isolated r h hf hb T
  rw [show (-1:ℤ)^(3-1)*(↑(3-1 : ℕ).factorial:ℤ) = 2 by decide] at hh
  exact hh

#print axioms batch_prod
#print axioms odd_tests
#print axioms isolated
#print axioms three
end OMA.S_half_connected_spanning_subgraphs.Tests
