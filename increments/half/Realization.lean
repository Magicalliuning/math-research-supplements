import Approximants
import Double

/-! The sole remaining sufficient condition for this route is exact realization
of the two dyadic probabilities in some right neighborhood of zero split mass. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join

def Realization : Prop :=
  ∃ L : ℕ, ∀ h x y : ℕ, 0 < y → L*y < 2^h → x < 2^h →
    17*x^2 = 16*(2^h)^2 + 4*y^2 →
      ∃ k : ℕ, ∃ H : SimpleGraph (Fin (k+2)), ¬H.Adj 0 1 ∧
        2^h * {A | A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard = x * 2^H.edgeSet.ncard ∧
        2^h * {A | (A ≤ H ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧
          ¬A.Reachable 0 1}.ncard = y * 2^H.edgeSet.ncard

theorem anchor_witness : ∃ D : SimpleGraph (Fin 5), 2^D.edgeSet.ncard = 128 ∧
    {A | A ≤ D ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i}.ncard = 68 ∧
    {A | (A ≤ D ∧ ∀ i, A.Reachable 0 i ∨ A.Reachable 1 i) ∧
      ¬A.Reachable 0 1}.ncard = 16 := ⟨anchor,anchor_counts⟩

private theorem conic_clear {q x y T Y B : ℕ} (hq : 0 < q)
    (he : 17*x^2 = 16*q^2 + 4*y^2)
    (hx : q*Y = x*T) (hy : q*B = y*T) :
    17 * Y^2 = 16*T^2 + 4*B^2 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q^2 by positivity)
  calc
    _ = 17 * (q*Y)^2 := by ring
    _ = (17*x^2)*T^2 := by rw [hx]; ring
    _ = 16*q^2*T^2 + 4*(q*B)^2 := by rw [he,hy]; ring
    _ = _ := by ring

theorem realization_suffices (hr : Realization) :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite := by
  obtain ⟨L,hreal⟩ := hr
  apply unbounded_double
  intro N
  let bound := (Finset.range (N+1)).sup fun r => 2^Nat.card (Sym2 (Fin (r+2)))
  obtain ⟨h,x,y,hy,hsmall,hx,hconic⟩ := HalfUnits.small_points (L+bound)
  obtain ⟨k,H,hf,hY,hB⟩ := hreal h x y hy
    (lt_of_le_of_lt (Nat.mul_le_mul_right y (Nat.le_add_right _ _)) hsmall) hx hconic
  change 2^h * Y H = x * T H at hY
  change 2^h * B H = y * T H at hB
  refine ⟨k,?_,H,hf,conic_clear (Nat.two_pow_pos h) hconic hY hB⟩
  by_contra! hk
  have ht : T H ≤ bound := by
    have hs : H.edgeSet.ncard ≤ Nat.card (Sym2 (Fin (k+2))) := Set.ncard_le_card _
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
      (Finset.le_sup (f:=fun r => 2^Nat.card (Sym2 (Fin (r+2))))
        (Finset.mem_range.mpr (show k < N+1 by omega)))
  have hp : 0 < B H := Nat.pos_of_mul_pos_left (hB.symm ▸
    (Nat.mul_pos hy (show 0 < T H by unfold T; positivity)) : 0 < 2^h*B H)
  have hle : 2^h ≤ (L+bound)*y := by
    calc
      _ ≤ 2^h*B H := Nat.le_mul_of_pos_right _ hp
      _ = T H*y := by rw [hB,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right y (by omega)
  exact (not_lt_of_ge hle) hsmall

#print axioms anchor_witness
#print axioms realization_suffices
end OMA.S_half_connected_spanning_subgraphs.Join
