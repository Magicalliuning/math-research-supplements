import Pinned45
import Pinned40
import Single28
import Single56
import Wide58
import Wide61
import Pinned16
import Confinement

namespace DelacorteRadialBound.Eight
open Finset

def tight (q : Layout) := residual q ∧ q 44=48 ∧ q 39=15 ∧
    q 27=55 ∧ q 55=8 ∧ q 15=49

theorem avoidTwo {i s t : Fin 64} (p : i ≠ s) (r : i ≠ t) :
    ([s.val,t.val] : List ℕ).contains i.val = false := by
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_false_iff,
    beq_eq_false_iff_ne]
  exact ⟨fun e => p (Fin.ext e),fun e => r (Fin.ext e)⟩

theorem compress (q : Layout) (h : residual q) (ex : 550468 < objective q) : tight q := by
  refine ⟨h,?_⟩
  obtain ⟨a,b,c,d,e,g,f,u,v,w,x⟩ := h
  have ne : ¬ siteScore (physical q) ≤ 137617 := fun p => ex.not_ge (cap q p)
  have h45 : q 44=48 := by
    by_contra hx
    have t := avoid hx
    rw [← indexed] at t
    exact ne ((Pack.Pinned45.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) (placed g) (placed u) (placed v) (placed w) t).trans (by decide))
  have h40 : q 39=15 := by
    by_contra hx
    have t := avoid hx
    rw [← indexed] at t
    exact ne ((Pack.Pinned40.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) (placed g) (placed u) (placed v) (placed w)
      (placed h45) t).trans (by decide))
  have h28 : q 27=55 := by
    by_contra hx
    have t := avoid hx
    rw [← indexed] at t
    exact ne ((Pack.Single28.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) (placed g) (placed u) (placed v) (placed w)
      (placed h45) (placed h40) t).trans (by decide))
  have h56 : q 55=8 := by
    by_contra hx
    have t := avoid hx
    rw [← indexed] at t
    exact ne ((Pack.Single56.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) (placed g) (placed u) (placed v) (placed w)
      (placed h45) (placed h40) t).trans (by decide))
  have h16 : q 15=40 ∨ q 15=49 := by
    by_contra! hx
    have t := avoidTwo hx.1 hx.2
    rw [← indexed] at t
    exact ne ((Pack.Pinned16.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) (placed g) (placed u) (placed v) (placed w)
      (placed h45) (placed h40) t).trans (by decide))
  refine ⟨h45,h40,h28,h56,h16.resolve_left ?_⟩
  intro k
  apply ne
  rcases x with h20|h20
  · exact (Pack.Wide58.cap (physical q) (placed f) (placed k) (placed v) (placed h20)
      (placed e) (placed h28) (placed b) (placed d) (placed h40) (placed g) (placed h45)
      (placed c) (placed u) (placed h56) (placed a) (placed w)).trans (by decide)
  exact Pack.Wide61.cap (physical q) (placed f) (placed k) (placed v) (placed h20)
      (placed e) (placed h28) (placed b) (placed d) (placed h40) (placed g) (placed h45)
      (placed c) (placed u) (placed h56) (placed a) (placed w)

theorem exact_tight :
    (∀ q, inherited q → objective q ≤ 550468) ↔
    (∀ q, tight q → objective q ≤ 550468) := by
  rw [exact_residual]
  exact ⟨fun h q p => h q p.1,fun h q p =>
    le_of_not_gt (fun big => big.not_ge (h q (compress q p big)))⟩

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.exact_tight
#print axioms DelacorteRadialBound.Eight.compress
#print axioms DelacorteRadialBound.Eight.exact_tight
