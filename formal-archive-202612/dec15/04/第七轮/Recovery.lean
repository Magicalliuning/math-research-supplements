import Mathlib

namespace Recovery04
open Finset
set_option maxHeartbeats 450000

/-- If all columns of a full-rank flattening lift through a submodule,
then so does the entire image. Used with L(u) = u ⊗ x. -/
theorem slice {F U W : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] (S : Set U) (L : U →ₗ[F] W)
    (T : Submodule F W) (h : ∀ u ∈ S, L u ∈ T) :
    ∀ u ∈ Submodule.span F S, L u ∈ T := by
  have hb : Submodule.span F S ≤ T.comap L := Submodule.span_le.mpr (by
    intro u hu
    exact h u hu)
  exact fun _ hu => hb hu

/-- A scaled projection is determined by its image and kernel. -/
theorem projection {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (A B : W →ₗ[F] W) (l : F) (hl : l ≠ 0)
    (ha : ∀ x, A (A x) = l • A x) (hb : ∀ x, B (B x) = l • B x)
    (hu : LinearMap.range A = LinearMap.range B)
    (hv : LinearMap.ker A = LinearMap.ker B) : A = B := by
  apply LinearMap.ext
  intro x
  have hx : A x ∈ LinearMap.range B := hu ▸ LinearMap.mem_range_self A x
  obtain ⟨y,hy⟩ := hx
  have hz : A x - l • x ∈ LinearMap.ker B := by
    rw [← hv, LinearMap.mem_ker, map_sub, map_smul, ha, sub_self]
  rw [LinearMap.mem_ker, map_sub, map_smul, ← hy, hb, hy, ← smul_sub] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hl)

/-- Two reflected products agree in both orderings. -/
theorem reflected {A B C D : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 ≤ C)
    (h : A*B = C*D) (k : A*C = B*D) : A = D ∧ B = C := by
  have h1 : A * (B-C) * (B+C) = 0 := by linear_combination B*h - C*k
  have h2 := (mul_eq_zero.mp h1).resolve_right (by linarith)
  have h3 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha.ne')
  subst C
  exact ⟨mul_right_cancel₀ hb.ne' (h.trans (mul_comm B D)),rfl⟩

/-- A sum of two independent coordinates cannot be a two-valued sign
function unless one of the coordinates is constant. -/
theorem two_values {a b c d : ℂ} (h : (a+c)^2 = 1) (i : (a+d)^2 = 1)
    (j : (b+c)^2 = 1) (k : (b+d)^2 = 1) : a=b ∨ c=d := by
  have hz : 2*(a-b)*(c-d) = 0 := by linear_combination h-i-j+k
  rcases mul_eq_zero.mp hz with h'|h'
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (by norm_num)))
  · exact Or.inr (sub_eq_zero.mp h')

/-- Disjoint positive edges already consume the second moment. -/
theorem matching {I : Type*} [Fintype I] (p q : I → ℝ) (rest : ℝ)
    (h : (∑ i, (p i ^ 2 + q i ^ 2)) + rest = 1/13)
    (k : (∑ i, p i * q i) = 1/26) : rest ≤ 0 := by
  have ht : 2 * (∑ i, p i * q i) ≤ ∑ i, (p i ^ 2 + q i ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (p i-q i)]
  linarith

/-- On a five-cycle an isolated positive vertex leaves at most one edge.
The cycle is rotated with that vertex in slot a. -/
theorem isolated (a b c d e : Bool) (hb : b = false) (he : e = false) :
    (a && b).toNat + (b && c).toNat + (c && d).toNat +
      (d && e).toNat + (e && a).toNat ≤ 1 := by
  simp [hb, he]
  cases c <;> cases d <;> decide

#print axioms slice
#print axioms projection
#print axioms reflected
#print axioms two_values
#print axioms matching
#print axioms isolated
end Recovery04
