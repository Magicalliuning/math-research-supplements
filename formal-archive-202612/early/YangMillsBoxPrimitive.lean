import YangMillsCubicalPrimitive

namespace YangMillsCubicalPrimitive
variable {A : Type*} [AddCommGroup A]

/-- Coordinate lengths count edges. A vertex at the upper endpoint is allowed. -/
def Fits : List ℕ → Cell → Prop
  | [], [] => True
  | n::L, .v x::c => x ≤ n ∧ Fits L c
  | n::L, .e x::c => x < n ∧ Fits L c
  | _, _ => False

theorem h_local (L : List ℕ) (f g : Cochain A)
    (agree : ∀ cell, Fits L cell → f cell = g cell) (cell : Cell)
    (inside : Fits L cell) : h f cell = h g cell := by
  induction L generalizing f g cell with
  | nil => cases cell <;> simp_all [Fits,h]
  | cons n L ih =>
    cases cell with
    | nil => rfl
    | cons a c =>
      cases a with
      | e x => rfl
      | v x =>
        obtain ⟨hx, hc⟩ := inside
        simp only [h]
        congr 1
        · exact Finset.sum_congr rfl fun t ht =>
            agree (.e t::c) ⟨(Finset.mem_range.mp ht).trans_le hx,hc⟩
        · apply ih (fun s => f (.v 0::s)) (fun s => g (.v 0::s)) _ c hc
          exact fun s hs => agree (.v 0::s) ⟨Nat.zero_le _,hs⟩

/-- No closed extension to an infinite lattice is assumed. Integration stays in B. -/
theorem box_primitive (L : List ℕ) (f : Cochain A)
    (closed : ∀ cell, Fits L cell → d f cell = 0) (cell : Cell)
    (inside : Fits L cell) (hs : positive cell = true) : d (h f) cell = f cell := by
  have eqn := contraction f cell
  have z := h_local L (d f) 0 closed cell inside
  rwa [z,h_zero,add_zero,corner_positive f cell hs,sub_zero] at eqn
end YangMillsCubicalPrimitive
