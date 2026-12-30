import Mathlib.Tactic

/- Local proof obligations in the sparse clique construction.
   These do not formalize the sampling or the asymptotic theorem. -/
namespace SparseCliques

open Finset
section Deterministic
variable {V : Type*} [DecidableEq V]
abbrev Block (V : Type*) := Finset V

def mono (h : Finset V → Bool) (C : Block V) (c : Bool) : Prop :=
  ∀ e : Finset V, e ⊆ C → e.card = 3 → h e = c

def covered (A : Set (Block V)) (C : Block V) : Prop :=
  ∀ p : Finset V, p ⊆ C → p.card = 2 →
    ∃ B ∈ A, p ⊆ B ∧ 3 ≤ (B ∩ C).card

/-- The second step in the switch argument, with no probabilistic assumptions. -/
theorem exact_switches (h : Finset V → Bool) (A : Bool → Set (Block V))
    (onState : Block V → Bool) (mark : Block V → Finset V)
    (C : Block V) (c : Bool)
    (gate : mono h C c → covered (A c) C)
    (noExtra : covered (A c) C → C ∈ A c)
    (inside : C ∈ A c → mark C ⊆ C)
    (triple : C ∈ A c → (mark C).card = 3)
    (off : C ∈ A c → onState C = false → h (mark C) ≠ c)
    (lit : C ∈ A c → onState C = true → mono h C c) :
    mono h C c ↔ C ∈ A c ∧ onState C = true := by
  constructor
  · intro hm
    have hc := noExtra (gate hm)
    refine ⟨hc, ?_⟩
    cases hs : onState C with
    | false => exact (off hc hs (hm _ (inside hc) (triple hc))).elim
    | true => rfl
  · rintro ⟨hc, ht⟩
    exact lit hc ht

/-- Two cliques sharing a fixed triple have to coincide in a packing. -/
theorem unique_extension (A : Set (Block V))
    (pack : ∀ C ∈ A, ∀ D ∈ A, C ≠ D → (C ∩ D).card ≤ 2)
    (C D P : Block V) (hc : C ∈ A) (hd : D ∈ A)
    (h : 3 ≤ P.card) (x : P ⊆ C) (y : P ⊆ D) : C = D := by
  by_contra hne
  have u := card_le_card (subset_inter x y)
  have v := pack C hc D hd hne
  omega
end Deterministic

theorem repeat_cap (q t u occupied : ℕ) (ht : t = (37*q)/100) (hu : u=q/8)
    (h : occupied ≤ t + u) : 200*occupied ≤ 99*q := by omega

theorem side_nonempty (q x y z : ℕ) (hq : 200 ≤ q) (sum : x+y+z = q)
    (smallX : 200*x ≤ 99*q) (smallY : 200*y ≤ 99*q) : 2 ≤ z := by omega

theorem cost_arity (s θ : ℝ) (hs : 3 ≤ s) (ht : 0 ≤ θ) :
    (1-θ)*s ≤ 3*(s-2-θ) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) ht]

theorem cost_star (s θ : ℝ) (hs : 3 ≤ s) (ht : 0 ≤ θ) :
    (1-θ)*(s-1) ≤ 2*(s-2-θ) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) ht]

theorem cost_pairs (s θ : ℝ) (hs : 3 ≤ s) (ht : 0 ≤ θ) (hθ : θ < 1) :
    s*(s-1) ≤ (s+6/(1-θ))*(s-2-θ) := by
  have hc : (1+θ)*(s*(1-θ)) ≤ 6*(s-2-θ) := by
    have hpos := mul_nonneg (show (0:ℝ) ≤ s by linarith) (sub_nonneg.mpr hθ.le)
    have h := mul_le_mul_of_nonneg_right (show 1+θ ≤ (2:ℝ) by linarith) hpos
    linarith [cost_arity s θ hs ht]
  rw [add_mul, div_mul_eq_mul_div]
  have hh : s*(1+θ) ≤ 6*(s-2-θ)/(1-θ) := by
    rw [le_div_iff₀ (sub_pos.mpr hθ)]
    nlinarith
  linarith

theorem sum_cost {I : Type*} (T : Finset I) (s : I → ℝ) (θ b : ℝ)
    (hb : ∀ i ∈ T, s i ≤ b) (hs : ∀ i ∈ T, 3 ≤ s i)
    (ht : 0 ≤ θ) (hθ : θ < 1) :
    (∑ i ∈ T, s i * (s i-1)) ≤ (b+6/(1-θ))*(∑ i ∈ T, (s i-2-θ)) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => (cost_pairs _ _ (hs i hi) ht hθ).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [hb i hi]) (by linarith [hs i hi])

/-- The three edge responses of the signed K_(a+2) adjustment.
    Multiply all weights by a(a-1). -/
theorem gadget (a : ℚ) :
    a*(a-1)/2*2 = a*(a-1) ∧
    (a-1)*(a-2)/2*2 + (a-1)*(-(a-2)) = 0 ∧
    (a-2)*(a-3)/2*2 + 2*(a-2)*(-(a-2)) + (a-1)*(a-2) = 0 := by
  constructor
  · ring
  constructor <;> ring

/-- From E X=q/3 and the hypergeometric variance to the two factorial moments. -/
theorem allocation (q n z : ℝ) (hn : 3*n-1 ≠ 0) (hn' : n ≠ 0)
    (hv : z = q^2/9 + (2*q/9)*(3*n-q)/(3*n-1)) :
    z-q/3 = q*(q-1)/((3*n)*(3*n-1))*n*(n-1) ∧
    (q*(q/3)-z)/2 = q*(q-1)/((3*n)*(3*n-1))*n^2 := by
  subst z
  constructor <;> field_simp <;> ring

#print axioms exact_switches
#print axioms unique_extension
#print axioms repeat_cap
#print axioms side_nonempty
#print axioms cost_arity
#print axioms cost_star
#print axioms cost_pairs
#print axioms sum_cost
#print axioms gadget
#print axioms allocation
end SparseCliques
