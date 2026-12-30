import Mathlib.Tactic

/- A finite-interface calculus. These statements are conditional on the cover
and packing inequalities in the note. The graph decomposition is
proved separately in writing. -/
namespace FourEdge
open Finset

theorem induction_step (t h k p q : ℤ) (cover : t ≤ h + 3)
    (one : p + 1 ≤ k) (two : q + 2 ≤ k) (path : h ≤ p + q) :
    t ≤ 2*k := by omega

theorem tight_residual (t h k p q : ℤ) (gap : 2*k < t)
    (cover : t ≤ h + 3) (one : p + 1 ≤ k) (two : q + 2 ≤ k)
    (ih : h ≤ 2*p) : t = 2*k+1 ∧ h = 2*p ∧ k = p+1 ∧ q < p := by
  omega

theorem block_loss (r s f l : ℤ) (del : 2*l ≤ s+r-f) (hered : 0 ≤ f)
    (narrow : r ≤ s+1) : l ≤ s := by omega

theorem component_sum {ι : Type} (D : Finset ι) (s l : ι → ℤ)
    (ok : ∀ i ∈ D, l i ≤ s i) :
    ∑ i ∈ D, l i ≤ ∑ i ∈ D, s i := by
  exact Finset.sum_le_sum ok

theorem path_bound (t n b p s m l : ℤ) (cover : t ≤ 2*b+(2*p-s)+m)
    (pack : b+m+(p-l) ≤ n) (budget : l ≤ s) :
    t ≤ n+(b+p) := by omega

theorem two_budgets (t n b p s m l d a u : ℤ)
    (cover : t ≤ 2*b+(2*p-s)+d+a) (pack : b+m+(p-l) ≤ n)
    (charge : 2*l = s+u) :
    2*n-t ≥ 2*m-u-d-a ∧ t-n-(b+p) ≤ a-m+l+d-s := by omega

theorem response (t n b r m h p a : ℤ) (cover : t ≤ 2*b+r+h+a)
    (pack : b+m+p ≤ n) (tight : t = 2*n) :
    2*m-r+(2*p-h) ≤ a := by omega

theorem necessary (g s M r u f : ℤ)
    (bounds : 1 ≤ g ∧ 0 ≤ s ∧ 2*g+s ≤ M ∧ M ≤ 4)
    (pack : 2*M - 2*g ≤ u+s-f) (loss : u ≤ r) (hered : 0 ≤ f) :
    g ≤ 2 ∧ s ≤ 2 ∧ M + (M-(2*g+s)) + f ≤ u ∧ M + f ≤ r ∧
    (r ≤ M → r = M ∧ M = 2*g+s ∧ u = M ∧ f = 0) := by
  omega

variable {E R : Type}

/-- An attained packing over each deleted set, with a global size cap.
The two numerical bounds concern a *common* pair t,n. -/
structure Interface (F : R → Finset E) (w : R → ℤ) (a p h : Finset E → ℤ)
    (t n b M : ℤ) : Prop where
  attained : ∀ Z, ∃ Q, Disjoint (F Q) Z ∧ w Q = a Z
  cap : ∀ Q, w Q ≤ M
  cover : ∀ Z, t ≤ 2*b+(Z.card : ℤ)+h Z+a Z
  packing : ∀ Q, b+w Q+p (F Q) ≤ n
  inherited : ∀ Z, h Z ≤ 2*p Z

variable {F : R → Finset E} {w : R → ℤ} {a p h : Finset E → ℤ} {t n b M : ℤ}

theorem disjoint_reply (I : Interface F w a p h t n b M) (Q : R) :
    ∃ Q', Disjoint (F Q') (F Q) ∧
      2*w Q - (F Q).card + (2*p (F Q) - h (F Q)) - (2*n-t) ≤ w Q' := by
  obtain ⟨Q',hd,he⟩ := I.attained (F Q)
  exact ⟨Q',hd,by
    have hc := I.cover (F Q)
    have hp := I.packing Q
    omega⟩

theorem disjoint_maximum (I : Interface F w a p h t n b M)
    (tight : t = 2*n) (Q : R) (mx : w Q = M)
    (thin : (F Q).card ≤ M) :
    (F Q).card = M ∧ h (F Q) = 2*p (F Q) ∧
    ∃ Q', Disjoint (F Q') (F Q) ∧ w Q' = M := by
  obtain ⟨Q', hd, hw⟩ := disjoint_reply I Q
  have cap := I.cap Q'
  have ih := I.inherited (F Q)
  exact ⟨by omega, by omega, Q', hd, by omega⟩

theorem strict_if_intersecting (I : Interface F w a p h t n b M)
    (Q : R) (mx : w Q = M) (thin : (F Q).card ≤ M)
    (hit : ∀ Q', w Q' = M → ¬ Disjoint (F Q') (F Q)) : t < 2*n := by
  obtain ⟨Q', hd, hw⟩ := disjoint_reply I Q
  have cap := I.cap Q'
  have ih := I.inherited (F Q)
  have ne : w Q' ≠ M := fun e => hit Q' e hd
  omega

#print axioms induction_step
#print axioms tight_residual
#print axioms block_loss
#print axioms component_sum
#print axioms path_bound
#print axioms two_budgets
#print axioms response
#print axioms necessary
#print axioms disjoint_reply
#print axioms disjoint_maximum
#print axioms strict_if_intersecting
end FourEdge
