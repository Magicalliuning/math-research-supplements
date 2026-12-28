import YangMillsBoxPrimitive

namespace YangMillsCubicalPrimitive
open scoped BigOperators
variable {A : Type*} [AddCommGroup A]

def dim : Cell → ℕ
  | [] => 0
  | .v _::s => dim s
  | .e _::s => dim s + 1

theorem h_add (f g : Cochain A) (s : Cell) : h (f+g) s = h f s + h g s := by
  induction s generalizing f g with
  | nil => simp [h]
  | cons a s ih =>
    cases a with
    | e x => simp [h]
    | v x =>
      change (∑ t ∈ Finset.range x, (f (.e t::s) + g (.e t::s))) +
        h ((fun c => f (.v 0::c)) + (fun c => g (.v 0::c))) s = _
      rw [Finset.sum_add_distrib,ih]
      simp only [h]; abel

def integrateLine : Cochain A →+ Cochain A where
  toFun := h
  map_zero' := funext h_zero
  map_add' f g := funext (h_add f g)

abbrev Chain (A : Type*) [AddCommGroup A] := Cochain A →+ A

def supported (L : List ℕ) (z : Chain A) : Prop :=
  ∀ f g, (∀ c, Fits L c → f c = g c) → z f = z g

def homogeneous (k : ℕ) (z : Chain A) : Prop :=
  ∀ f g, (∀ c, dim c = k → f c = g c) → z f = z g

theorem h_dim (c : Cell) (f g : Cochain A)
    (agree : ∀ t, dim t = dim c + 1 → f t = g t) : h f c = h g c := by
  induction c generalizing f g with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | e x => rfl
    | v x =>
      simp only [h]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => agree (.e t::s) rfl
      · apply ih
        exact fun t ht => agree (.v 0::t) ht

theorem positive_of_dim {s : Cell} (n : ℕ) (hs : dim s = n+1) : positive s = true := by
  induction s with
  | nil => simp [dim] at hs
  | cons a s ih =>
    cases a with
    | e x => rfl
    | v x => exact ih hs

/-- Fill a positive degree cycle in the very same rectangular box.
The chain acts on cochains, with boundary z ↦ (f ↦ z (d f)).
This includes mod-two chains, for which orientations drop out. -/
theorem compact_filling (L : List ℕ) (k : ℕ) (z : Chain A)
    (loc : supported L z) (grade : homogeneous (k+1) z)
    (cycle : ∀ f, z (d f) = 0) :
    ∃ b : Chain A, supported L b ∧ homogeneous (k+2) b ∧ ∀ f, b (d f) = z f := by
  refine ⟨z.comp integrateLine, ?_, ?_, ?_⟩
  · intro f g hg
    exact loc _ _ fun c hc => h_local L f g hg c hc
  · intro f g hg
    exact grade _ _ fun c hc => h_dim c f g fun t ht => hg t (by omega)
  · intro f
    have cz : z (corner f) = 0 := by
      rw [← z.map_zero]
      exact grade _ _ (fun c hc => corner_positive f c (positive_of_dim k hc))
    have idfun : d (h f) + h (d f) = f - corner f := funext (contraction f)
    have eqn := congrArg z idfun
    rw [map_add,map_sub,cz,sub_zero,cycle,zero_add] at eqn
    exact eqn
end YangMillsCubicalPrimitive
