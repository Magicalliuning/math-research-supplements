import Mathlib

/-!
Local algebra for the three-interface note.  The colouring identity, graphical
realisability, dimension and invariant-cone arguments are proved on paper.
-/
namespace ThreePort

/-- Determinant of the two one-edge insertion weights. X, Y are means,
    U is the joint probability and J the parallel-in-the-quotient probability. -/
theorem insertion (x h X Y U J : ℝ) :
    (x*(1-h*X))*(x*(1-h*Y)) - x^2*(1-h*X-h*Y+h^2*U-h*J) =
      x^2*h*(J-h*(U-X*Y)) := by ring

/-- Same-colour and opposite-colour terms, after pairing with the colour swap. -/
theorem exterior (h a b c d j k : ℝ) :
    (1-h*a)*(1-h*c)-h*j - (1-h*a)*(1-h*d) +
      ((1-h*b)*(1-h*d)-h*k - (1-h*b)*(1-h*c)) =
      h^2*(a-b)*(c-d)-h*(j+k) := by ring

/-- A 3-by-3 Schur complement from the flag kernel. -/
theorem schur (q a b c : ℝ) :
    q*(a^2+b^2+c^2)-((a+b)^2+(a+c)^2+(b+c)^2) =
      -(1-q)*(a^2+b^2+c^2)-(a+b+c)^2 := by ring

/-- Signed contraction for the subdivided triangle, after dividing by x^(n+1). -/
theorem triangle (q M : ℝ) :
    M*((q-1)+(1-q))+(q^2-1)+(1-q) = -(1-q)*q := by ring

/-- Suppress the positive cancellation term by a fixed relative error. -/
theorem discounted (q M ε : ℝ) (hq' : q < 1)
    (he : 1-q^2 < ε*M*q) :
    (1-q)+q*(M*((q-1)+(1-ε)*(1-q))+(q^2-1)+(1-q)) < 0 := by
  have hp := mul_neg_of_pos_of_neg (sub_pos.mpr hq') (sub_neg.mpr he)
  linarith only [hp]

/-- An irreducible family with a rank-one map A satisfying A² = -r A
    cannot preserve a proper nonzero convex cone. We use separately the
    two consequences of irreducibility: a nonzero stable cone spans, and
    a nonzero stable linear subspace is everything. -/
theorem no_cone {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set (V →ₗ[ℝ] V)) (K : Set V) (zeroK : (0 : V) ∈ K)
    (addK : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K)
    (scaleK : ∀ a : ℝ, 0 ≤ a → ∀ v ∈ K, a • v ∈ K)
    (stable : ∀ L ∈ S, ∀ v ∈ K, L v ∈ K)
    (irr : ∀ P : Submodule ℝ V, (∀ L ∈ S, ∀ v ∈ P, L v ∈ P) →
      (∃ v ∈ P, v ≠ 0) → P = ⊤)
    (nonzeroK : ∃ v ∈ K, v ≠ 0)
    (A : V →ₗ[ℝ] V) (hA : A ∈ S) (nz : ∃ z, A z ≠ 0)
    (r : ℝ) (hr : 0 < r) (neg : ∀ z, A (A z) = (-r) • A z) :
    K = Set.univ := by
  have full : Submodule.span ℝ K = ⊤ := by
    apply irr
    · intro L hL v hv
      have sub : Submodule.span ℝ K ≤ (Submodule.span ℝ K).comap L :=
        Submodule.span_le.mpr (fun u hu => Submodule.subset_span (stable L hL u hu))
      exact sub hv
    · obtain ⟨v, hv, hv'⟩ := nonzeroK
      exact ⟨v, Submodule.subset_span hv, hv'⟩
  have someA : ∃ v ∈ K, A v ≠ 0 := by
    by_contra! h
    have le : Submodule.span ℝ K ≤ LinearMap.ker A :=
      Submodule.span_le.mpr (fun v hv => LinearMap.mem_ker.mpr (h v hv))
    obtain ⟨z, hz⟩ := nz
    exact hz (LinearMap.mem_ker.mp (le (by rw [full]; exact Submodule.mem_top)))
  let P : Submodule ℝ V :=
    { carrier := {v | v ∈ K ∧ -v ∈ K}
      zero_mem' := ⟨zeroK, by simpa using zeroK⟩
      add_mem' := by
        intro u v hu hv
        exact ⟨addK u hu.1 v hv.1, by rw [neg_add]; exact addK _ hu.2 _ hv.2⟩
      smul_mem' := by
        intro a v hv
        change a • v ∈ K ∧ -(a • v) ∈ K
        rcases le_total 0 a with ha|ha
        · exact ⟨scaleK a ha v hv.1, by rw [← smul_neg]; exact scaleK a ha _ hv.2⟩
        · have ha' := neg_nonneg.mpr ha
          exact ⟨by simpa using scaleK (-a) ha' _ hv.2,
                 by simpa using scaleK (-a) ha' v hv.1⟩ }
  have allP : P = ⊤ := by
    apply irr
    · intro L hL v hv
      exact ⟨stable L hL v hv.1, by rw [← map_neg]; exact stable L hL _ hv.2⟩
    · obtain ⟨v, hv, hne⟩ := someA
      have hv' := stable A hA v hv
      have hop := scaleK r⁻¹ (inv_nonneg.mpr hr.le) _ (stable A hA _ hv')
      rw [neg, smul_smul, mul_neg, inv_mul_cancel₀ hr.ne', neg_one_smul] at hop
      exact ⟨A v, ⟨hv', hop⟩, hne⟩
  apply Set.eq_univ_of_forall
  intro v
  have hv : v ∈ P := by rw [allP]; exact Submodule.mem_top
  exact hv.1

/- Exact evaluation of the three colour types in §2 of 2611.01368v1,
   using the graph in that paper, without expanding over edge subsets. -/
def lam : ℚ := 1/100
def q0 : ℚ := lam^4
def wx (r : ℕ) : ℚ := (1+lam)^r
def vy (r : ℕ) : ℚ := (1+lam^2)^r

def term (a b : Bool) (rs : List ℕ) : ℚ :=
  let m := q0 - rs.length
  let F := (rs.map wx).sum + m
  let G := (rs.map fun r => (wx r)^2).sum + m
  let Y := (rs.map vy).sum + m
  let A := fun (r : ℕ) =>
    (if a then G+(2*lam^2+lam^4)*(wx r)^2 else (F+lam^2*wx r)^2) *
    (F+lam*wx r) * (if b then vy r else Y)
  (rs.map A).sum + m*A 0

def Z (a b : Bool) : ℚ :=
  q0*(q0-1)*(q0-2)*term a b [1,1,1] +
    3*q0*(q0-1)*term a b [2,1] + q0*term a b [3]

set_option maxHeartbeats 1000000 in
theorem rayleigh : Z true false * Z false true < Z false false * Z true true := by
  decide +kernel

#print axioms insertion
#print axioms exterior
#print axioms schur
#print axioms triangle
#print axioms discounted
#print axioms no_cone
#print axioms rayleigh
end ThreePort
