import PackedCertificate

/-! Rewriting products of two-term factors as shifts. -/
namespace OMA.S_half_connected_spanning_subgraphs.RootDP.Words

def fastSupport (d x y : ℕ) : List ℕ → ℕ
  | [] => 1
  | i :: u =>
    let z := fastSupport d x y u
    let t := z <<< (d * i)
    if i = x ∨ i = y then t else t + z

theorem support_shift (d : ℕ) (u : List ℕ) (x y : ℕ) :
    support d u x y = fastSupport d x y u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    unfold support at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, fastSupport, add_mul]
    simp only [pos, Nat.shiftLeft_eq, one_mul]
    rw [Nat.mul_comm (2 ^ (d * i))]
    split <;> simp

def fastBulk (d : ℕ) (u : List ℕ) (rooted : Bool) : List (ℕ × ℕ) → ℕ
  | [] => fastSupport d 0 0 u
  | (x,y) :: t =>
    let z := fastBulk d u rooted t
    if rooted = true ∨ (x ≠ 0 ∧ y ≠ 0)
    then z + (z &&& ((base d - 1) * fastSupport d x y u))
    else z

theorem bulk_shift (d : ℕ) (u : List ℕ) (rooted : Bool) (pairs : List (ℕ × ℕ)) :
    bulk d u rooted pairs = fastBulk d u rooted pairs := by
  induction pairs with
  | nil => exact support_shift d u 0 0
  | cons p t ih =>
    rcases p with ⟨x,y⟩
    rw [bulk, fastBulk, ih, edgeMask, support_shift]
    split <;> simp

#print axioms support_shift
#print axioms bulk_shift

end OMA.S_half_connected_spanning_subgraphs.RootDP.Words
