import Tiles
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial
namespace V13.Shell

inductive Formula where
  | c : ℤ → Formula
  | argX | argY
  | plus : Formula → Formula → Formula
  | sub : Formula → Formula → Formula
  | mul : Formula → Formula → Formula
  | pow : Formula → ℕ → Formula

namespace Formula

def run {R : Type} [CommRing R] (a b : R) : Formula → R
  | .c v => (v:R)
  | .argX => a
  | .argY => b
  | .plus s t => run a b s + run a b t
  | .sub s t => run a b s - run a b t
  | .mul s t => run a b s * run a b t
  | .pow s n => (run a b s)^n

def degree : Formula → ℕ
  | .c _ => 0
  | .argX | .argY => 1
  | .plus s t | .sub s t => max s.degree t.degree
  | .mul s t => s.degree+t.degree
  | .pow s n => n*s.degree

theorem map_run {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Formula) (a b : R) :
    f (u.run a b) = u.run (f a) (f b) := by
  induction u <;> simp_all only [run,map_intCast,map_add,map_sub,map_mul,map_pow]

theorem limit (u : Formula) (a b : Polynomial ℝ) (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) :
    (u.run a b).natDegree ≤ u.degree := by
  induction u with
  | c i => simp [run,degree]
  | argX => exact ha
  | argY => exact hb
  | plus s t p q => exact natDegree_add_le_of_le p q
  | sub s t p q => exact natDegree_sub_le_of_le p q
  | mul s t p q => exact natDegree_mul_le_of_le p q
  | pow s n p => exact natDegree_pow_le_of_le n p

theorem sevenZeros {P : Polynomial ℝ} (bound : P.natDegree ≤ 6)
    (zero : ∀ i : Fin 7, P.eval (i.val:ℝ) = 0) : P = 0 := by
  apply eq_zero_of_degree_lt_of_eval_index_eq_zero (v:=fun i : Fin 7 => (i.val:ℝ))
    Finset.univ
  · intro i _ j _ e
    change (i.val:ℝ) = j.val at e
    exact Fin.ext (by exact_mod_cast e)
  · apply degree_le_natDegree.trans_lt
    rw [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast (show P.natDegree < 7 by omega)
  exact fun i _ => zero i

def grid (u : Formula) : Bool :=
  decide (u.degree ≤ 6) &&
    decide (∀ i j : Fin 7, u.run (i.val:ℤ) (j.val:ℤ) = 0)

theorem exactGrid {u : Formula} (h : u.grid = true) (a b : ℝ) : u.run a b = 0 := by
  rw [grid,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  have pt (i j : Fin 7) : u.run (i.val:ℝ) (j.val:ℝ) = 0 := by
    have q := congrArg (Int.castRingHom ℝ) (h.2 i j)
    rw [map_run,map_zero] at q
    simpa only [Int.coe_castRingHom,Int.cast_natCast] using q
  have row (j : Fin 7) : u.run a (j.val:ℝ) = 0 := by
    have p : u.run X (C (j.val:ℝ)) = 0 := by
      apply sevenZeros ((limit _ _ _ (by simp) (by simp)).trans h.1)
      intro i
      change evalRingHom (i.val:ℝ) (u.run X (C (j.val:ℝ))) = 0
      rw [map_run]
      simpa using pt i j
    have q := congrArg (evalRingHom a) p
    rw [map_run,map_zero] at q
    simpa using q
  have p : u.run (C a) X = 0 := by
    apply sevenZeros ((limit _ _ _ (by simp) (by simp)).trans h.1)
    intro j
    change evalRingHom (j.val:ℝ) (u.run (C a) X) = 0
    rw [map_run]
    simpa using row j
  have q := congrArg (evalRingHom b) p
  rw [map_run,map_zero] at q
  simpa using q

def plug (a b : Formula) : Formula → Formula
  | .c v => .c v
  | .argX => a
  | .argY => b
  | .plus s t => .plus (plug a b s) (plug a b t)
  | .sub s t => .sub (plug a b s) (plug a b t)
  | .mul s t => .mul (plug a b s) (plug a b t)
  | .pow s n => .pow (plug a b s) n

theorem runPlug (u a b : Formula) (X Y : ℝ) :
    (plug a b u).run X Y = u.run (a.run X Y) (b.run X Y) := by
  induction u <;> simp_all only [run,plug]

theorem continuous (u : Formula) : Continuous (fun z : ℝ × ℝ => u.run z.1 z.2) := by
  induction u with
  | c v => exact continuous_const
  | argX => exact continuous_fst
  | argY => exact continuous_snd
  | plus _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n

end Formula
end V13.Shell
