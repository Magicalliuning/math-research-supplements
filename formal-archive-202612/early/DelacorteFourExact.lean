import DelacorteFourBound
import DelacorteFourMoments

namespace DelacorteFour

private theorem sum_list {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (f : α → M) (h : l.Nodup) : (∑ i ∈ l.toFinset, f i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    simp [ha, ih hl]

private theorem penalty_eq (p : I ≃ I) : groupPenalty p = penalty p := by
  have vals2 : (∑ j ∈ multiples 2, v (p j)) = g2 p := by
    rw [show multiples 2 = ([1,3,5,7,9,11,13,15] : List I).toFinset by decide +kernel,
      sum_list _ _ (by decide +kernel)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g2]
    abel
  have vals3 : (∑ j ∈ multiples 3, v (p j)) = g3 p := by
    rw [show multiples 3 = ([2,5,8,11,14] : List I).toFinset by decide +kernel,
      sum_list _ _ (by decide +kernel)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g3]
    abel
  have vals4 : (∑ j ∈ multiples 4, v (p j)) = g4 p := by
    rw [show multiples 4 = ([3,7,11,15] : List I).toFinset by decide +kernel,
      sum_list _ _ (by decide +kernel)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g4]
    abel
  have vals5 : (∑ j ∈ multiples 5, v (p j)) = g5 p := by
    rw [show multiples 5 = ([4,9,14] : List I).toFinset by decide +kernel,
      sum_list _ _ (by decide +kernel)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g5]
    abel
  have vals6 : (∑ j ∈ multiples 6, v (p j)) = g6 p := by
    rw [show multiples 6 = ([5,11] : List I).toFinset by decide +kernel,
      sum_list _ _ (by decide +kernel)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g6]
  have vals7 : (∑ j ∈ multiples 7, v (p j)) = g7 p := by
    rw [show multiples 7 = ([6,13] : List I).toFinset by decide +kernel,
      sum_list _ _ (by decide +kernel)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g7]
  have vals8 : (∑ j ∈ multiples 8, v (p j)) = g8 p := by
    rw [show multiples 8 = ([7,15] : List I).toFinset by decide +kernel,
      sum_list _ _ (by decide +kernel)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g8]
  rw [groupPenalty, show divisors = ([2,3,4,5,6,7,8] : List ℕ).toFinset by decide +kernel,
    sum_list _ _ (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    vals2,vals3,vals4,vals5,vals6,vals7,vals8, show Nat.totient 2 = 1 by decide,
    show Nat.totient 3 = 2 by decide,
    show Nat.totient 4 = 2 by decide,
    show Nat.totient 5 = 4 by decide,
    show Nat.totient 6 = 2 by decide,
    show Nat.totient 7 = 6 by decide,
    show Nat.totient 8 = 4 by decide, Nat.cast_one,Nat.cast_ofNat]
  unfold penalty
  ring

/-- Every 4 by 4 filling has Delacorte score at most 1392 for the upstream gcd metric. -/
theorem upper_four (e : Cell ≃ I) :
    OMA.S_oeis_a261177.val 4 (fun a => (e a).val + 1) ≤ 1392 := by
  let p : I ≃ I := e.symm.trans finProdFinEquiv
  have h := score_bound e
  have c := cost_lower p
  rw [radial_deficit, ← penalty_eq] at c
  change 4*(OMA.S_oeis_a261177.val 4 (fun a => (e a).val+1) : ℤ) ≤
    2560 + radial p - groupPenalty p at h
  omega

/- This attaining arrangement is the one used for lower_4 in the merged
A261177.R1 reduction, which points to Al Zimmermann's contest final report. -/
private def witness : Equiv.Perm I where
  toFun := ![7,2,3,14,13,0,1,5,4,10,12,6,11,8,9,15]
  invFun := ![5,6,1,2,8,7,11,0,13,14,9,12,10,4,3,15]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem exact_four : OMA.S_oeis_a261177.a 4 = 1392 := by
  let e : Cell ≃ I := finProdFinEquiv
  let σ : Equiv.Perm Cell := e.trans (witness.trans e.symm)
  unfold OMA.S_oeis_a261177.a
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro τ _
    exact upper_four (τ.trans e)
  · apply le_trans _ (Finset.le_sup
      (f := fun τ : Equiv.Perm Cell => OMA.S_oeis_a261177.val 4 (fun p => (e (τ p)).val + 1))
      (Finset.mem_univ σ))
    dsimp only [σ,e]
    decide +kernel

#print axioms upper_four
#print axioms exact_four
end DelacorteFour
