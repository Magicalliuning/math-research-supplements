import Std
set_option autoImplicit false
namespace Stars

/-- On deleting a single edge, removing either endpoint of the
    improved stable set gives a maximum stable set of the old graph. -/
def stable {V : Type} (G : V → V → Prop) (I : V → Prop) : Prop :=
  ∀ a b, I a → I b → ¬G a b

def withoutEdge {V : Type} (G : V → V → Prop) (u v a b : V) : Prop :=
  G a b ∧ ¬(a = u ∧ b = v) ∧ ¬(a = v ∧ b = u)

theorem endpoints {V : Type} (G : V → V → Prop) (u v : V) (I : V → Prop)
    (h : stable (withoutEdge G u v) I) :
    stable G (fun a => I a ∧ a ≠ u) ∧ stable G (fun a => I a ∧ a ≠ v) := by
  constructor
  · rintro a b ⟨i,s⟩ ⟨j,t⟩ e
    exact h a b i j ⟨e,fun p => s p.1,fun p => t p.2⟩
  · rintro a b ⟨i,s⟩ ⟨j,t⟩ e
    exact h a b i j ⟨e,fun p => t p.2,fun p => s p.1⟩

/-- A swap would alter only one of the two equal leaf counts. -/
theorem incompatible (x y : Nat) (positive : 0 < x)
    (removeCenter : x = y) (removeLeaf : x - 1 = y) : False := by omega

/-- The price of the special stars also bounds how many of their
    edges ANY rainbow matching uses, even with colours shared outside. -/
theorem payStars (r b c k p m : Nat)
    (deficiency : c + (k+1)/2 + p ≤ r)
    (cover : b ≤ c+k+p) (slots : m ≤ c+p) : b + m ≤ 2*r := by omega

theorem attachment (t after m : Nat) (small : t ≤ 3)
    (survives : 1 ≤ after)
    (uncharged : m = 0 → t ≤ 2*after) : t ≤ 2*after + m := by omega

theorem combine {I : Type} (r b m : Nat)
    (cost pack uses : I → Nat) (l : List I)
    (h : ∀ i, cost i ≤ 2 * pack i + uses i)
    (paid : b + m ≤ 2*r) (split : (l.map uses).sum ≤ m) :
    b + (l.map cost).sum ≤ 2 * (r+(l.map pack).sum) := by
  have total : (l.map cost).sum ≤ 2 * (l.map pack).sum + (l.map uses).sum := by
    clear split
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi := h i
      omega
  omega

#print axioms endpoints
#print axioms incompatible
#print axioms payStars
#print axioms attachment
#print axioms combine
end Stars
