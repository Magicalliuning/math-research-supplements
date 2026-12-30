import Mathlib.Tactic

/-! Coordinate contraction of an anchored rectangular cubical complex.
Every evaluation in the contraction stays in the coordinate hull of its cell. -/
namespace YangMillsCubicalPrimitive
open scoped BigOperators
inductive AxisCell where
  | v (x : ℕ)
  | e (x : ℕ)
deriving DecidableEq

abbrev Cell := List AxisCell
variable {A : Type*} [AddCommGroup A]
abbrev Cochain (A : Type*) := Cell → A

def d (f : Cochain A) : Cell → A
  | [] => 0
  | .v x :: s => d (fun c => f (.v x :: c)) s
  | .e x :: s => f (.v (x+1) :: s) - f (.v x :: s) - d (fun c => f (.e x :: c)) s

def h (f : Cochain A) : Cell → A
  | [] => 0
  | .e _ :: _ => 0
  | .v x :: s => (∑ t ∈ Finset.range x, f (.e t :: s)) + h (fun c => f (.v 0 :: c)) s

def corner (f : Cochain A) : Cell → A
  | [] => f []
  | .e _ :: _ => 0
  | .v _ :: s => corner (fun c => f (.v 0 :: c)) s

theorem d_add (f g : Cochain A) (s : Cell) :
    d (f+g) s = d f s + d g s := by
  induction s generalizing f g with
  | nil => simp [d]
  | cons a s ih =>
    cases a with
    | v x => exact ih (fun c => f (.v x :: c)) (fun c => g (.v x :: c))
    | e x =>
      change (f _ + g _) - (f _ + g _) - d ((fun c => f (.e x :: c)) +
        (fun c => g (.e x :: c))) s = _ + _
      rw [ih]
      simp only [d]
      abel

theorem d_zero (s : Cell) : d (0 : Cochain A) s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | v x => exact ih
    | e x => change (0:A) - 0 - d 0 s = 0; rw [ih]; simp

private theorem d_prefix (f : Cochain A) (x : ℕ) (s : Cell) :
    d (fun c => ∑ t ∈ Finset.range x, f (.e t :: c)) s =
    ∑ t ∈ Finset.range x, d (fun c => f (.e t :: c)) s := by
  induction x with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact d_zero s
  | succ x ih =>
    simp only [Finset.sum_range_succ]
    exact (d_add (fun c => ∑ t ∈ Finset.range x, f (.e t :: c))
      (fun c => f (.e x :: c)) s).trans (by rw [ih])

private theorem telescopes (f : ℕ → A) (x : ℕ) :
    (∑ t ∈ Finset.range x, (f (t+1)-f t)) = f x-f 0 := by
  induction x with
  | zero => simp
  | succ x ih => rw [Finset.sum_range_succ,ih]; abel

theorem contraction (f : Cochain A) (s : Cell) :
    d (h f) s + h (d f) s = f s - corner f s := by
  induction s generalizing f with
  | nil => simp [d,h,corner]
  | cons a s ih =>
    cases a with
    | e x =>
      simp only [d,h,corner,Finset.sum_range_succ]
      rw [show d (fun _ : Cell => (0:A)) s = 0 from d_zero s]
      abel
    | v x =>
      change d ((fun c => ∑ t ∈ Finset.range x, f (.e t :: c)) +
        h (fun c => f (.v 0 :: c))) s +
        ((∑ t ∈ Finset.range x, ((f (.v (t+1)::s)-f (.v t::s)) -
          d (fun c => f (.e t::c)) s)) + h (d (fun c => f (.v 0 :: c))) s) = _
      rw [d_add,d_prefix,Finset.sum_sub_distrib,telescopes (fun t => f (.v t::s))]
      let g : Cochain A := fun c => f (.v 0::c)
      calc
        _ = f (.v x::s) - f (.v 0::s) + (d (h g) s + h (d g) s) := by dsimp [g]; abel
        _ = _ := by rw [ih]; change f _ - f _ + (f _ - corner g s) = f _ - corner g s; abel

def positive : Cell → Bool
  | [] => false
  | .e _ :: _ => true
  | .v _ :: s => positive s

theorem corner_positive (f : Cochain A) (s : Cell) (hs : positive s = true) :
    corner f s = 0 := by
  induction s generalizing f with
  | nil => simp [positive] at hs
  | cons a s ih => cases a with
    | e x => rfl
    | v x => exact ih _ hs

theorem h_zero (s : Cell) : h (0 : Cochain A) s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | e x => rfl
    | v x => simp only [h,Pi.zero_apply,Finset.sum_const_zero,zero_add]; exact ih

theorem closed_primitive (f : Cochain A) (closed : d f = 0) (s : Cell)
    (hs : positive s = true) : d (h f) s = f s := by
  have id := contraction f s
  rwa [closed,h_zero,add_zero,corner_positive f s hs,sub_zero] at id
end YangMillsCubicalPrimitive
