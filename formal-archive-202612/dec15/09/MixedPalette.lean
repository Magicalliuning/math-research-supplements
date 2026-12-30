import Mathlib.Tactic

/- Numerical core of the split-level obstruction. A derivation records
   both orientations at a pivot, not a disjoint partition into all its
   children. The realization by ordered level-pair colorings is on paper. -/
namespace Erdos564MixedPalette

def weight (p h z : ℕ) : ℕ := p ^ z * (h + z).choose z
def bound (p a b z : ℕ) : ℕ := a * b * weight p (a+b) z

theorem weight_mono (p z : ℕ) {h h' : ℕ} (hle : h ≤ h') :
    weight p h z ≤ weight p h' z :=
  Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

theorem pascal (p h z : ℕ) :
    weight p (h+1) (z+1) = weight p h (z+1) + p * weight p (h+1) z := by
  unfold weight
  rw [show h + 1 + (z + 1) = (h + 1 + z) + 1 by omega,
      Nat.choose_succ_succ', show h + (z + 1) = h + 1 + z by omega, pow_succ]
  ring

theorem split_bound {p a b z l r : ℕ} (hs : l + r ≤ a) :
    bound p l b z + bound p r b z ≤ bound p a b z := by
  unfold bound
  calc
    _ ≤ l * b * weight p (a+b) z + r * b * weight p (a+b) z :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (weight_mono _ _ (by omega)))
        (Nat.mul_le_mul_left _ (weight_mono _ _ (by omega)))
    _ = (l + r) * b * weight p (a+b) z := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)

theorem swap (p a b z : ℕ) : bound p a b z = bound p b a z := by
  unfold bound
  rw [Nat.mul_comm a b, Nat.add_comm a b]

theorem budget {p : ℕ} (hp : 0 < p) (a b z : ℕ) :
    2 + bound p a (b+1) (z+1) + bound p (a+1) b (z+1) +
      2*p*bound p (a+1) (b+1) z ≤ 2*bound p (a+1) (b+1) (z+1) := by
  have hpos : 0 < weight p (a+b+1) (z+1) :=
    Nat.mul_pos (pow_pos hp _) (Nat.choose_pos (by omega))
  have hs : 2 ≤ (a+b+2) * weight p (a+b+1) (z+1) := by
    exact (show 2 ≤ a+b+2 by omega).trans (Nat.le_mul_of_pos_right _ hpos)
  unfold bound
  rw [show a + (b+1) = a+b+1 by omega, show a+1+b = a+b+1 by omega,
    show a+1+(b+1) = a+b+1+1 by omega, pascal p (a+b+1) z]
  linarith only [hs]

/-- a and b bound the two main clique sizes minus one. z is the sum
    of the other p budgets. The last argument is the number of levels. -/
inductive Profile (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | leaf (a b z : ℕ) : Profile p a b z 0
  | fork {a b z n l r u v x y t w : ℕ} {f : Fin (2*p) → ℕ}
      (h0 : l + r ≤ a) (h1 : u + v ≤ b)
      (count : 2 * n = (x+y) + (t+w) + ∑ i, f i)
      (left0 : Profile p l (b+1) (z+1) x)
      (right0 : Profile p r (b+1) (z+1) y)
      (left1 : Profile p (a+1) u (z+1) t)
      (right1 : Profile p (a+1) v (z+1) w)
      (other : ∀ i, Profile p (a+1) (b+1) z (f i)) :
      Profile p (a+1) (b+1) (z+1) (n+1)

theorem height_bound {p a b z n : ℕ} (hp : 0 < p) (h : Profile p a b z n) :
    n ≤ bound p a b z := by
  induction h with
  | leaf => exact Nat.zero_le _
  | @fork a b z n l r u v x y t w f h0 h1 count _ _ _ _ _ ix iy it iw io =>
    have hxy : x + y ≤ bound p a (b+1) (z+1) :=
      (Nat.add_le_add ix iy).trans (split_bound h0)
    have htw : t + w ≤ bound p (a+1) b (z+1) := by
      apply (Nat.add_le_add it iw).trans
      rw [swap p (a+1) u, swap p (a+1) v, swap p (a+1) b]
      exact split_bound h1
    have hf : ∑ i, f i ≤ 2*p*bound p (a+1) (b+1) z := by
      calc
        _ ≤ ∑ _i : Fin (2*p), bound p (a+1) (b+1) z :=
          Finset.sum_le_sum fun i _ => io i
        _ = _ := by simp
    have hb := budget hp a b z
    omega

#print axioms pascal
#print axioms split_bound
#print axioms budget
#print axioms height_bound
end Erdos564MixedPalette
