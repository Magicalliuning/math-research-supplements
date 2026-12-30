import DelacorteFourData

namespace DelacorteFour
def g2 (p : I ≃ I) : V := v (p 1) + v (p 3) + v (p 5) + v (p 7) + v (p 9) + v (p 11) + v (p 13) + v (p 15)
def g3 (p : I ≃ I) : V := v (p 2) + v (p 5) + v (p 8) + v (p 11) + v (p 14)
def g4 (p : I ≃ I) : V := v (p 3) + v (p 7) + v (p 11) + v (p 15)
def g5 (p : I ≃ I) : V := v (p 4) + v (p 9) + v (p 14)
def g6 (p : I ≃ I) : V := v (p 5) + v (p 11)
def g7 (p : I ≃ I) : V := v (p 6) + v (p 13)
def g8 (p : I ≃ I) : V := v (p 7) + v (p 15)

def penalty (p : I ≃ I) : ℤ := N (g2 p) + 2*N (g3 p) + 2*N (g4 p) +
  4*N (g5 p) + 2*N (g6 p) + 6*N (g7 p) + 4*N (g8 p)

private theorem odd3 (a b c : I) : N (v a+v b+v c) = 2 ∨ 10 ≤ N (v a+v b+v c) := by
  obtain ⟨a1,a2⟩ := coord_odd a
  obtain ⟨b1,b2⟩ := coord_odd b
  obtain ⟨c1,c2⟩ := coord_odd c
  apply odd_norm
  · change ((v a).1+(v b).1+(v c).1)%2 = 1
    omega
  · change ((v a).2+(v b).2+(v c).2)%2 = 1
    omega

private theorem odd5 (a b c d e : I) :
    N (v a+v b+v c+v d+v e) = 2 ∨ 10 ≤ N (v a+v b+v c+v d+v e) := by
  obtain ⟨a1,a2⟩ := coord_odd a
  obtain ⟨b1,b2⟩ := coord_odd b
  obtain ⟨c1,c2⟩ := coord_odd c
  obtain ⟨d1,d2⟩ := coord_odd d
  obtain ⟨e1,e2⟩ := coord_odd e
  apply odd_norm
  · change ((v a).1+(v b).1+(v c).1+(v d).1+(v e).1)%2 = 1
    omega
  · change ((v a).2+(v b).2+(v c).2+(v d).2+(v e).2)%2 = 1
    omega

/-- The combined rearrangement deficit and divisor penalty is always at least 28.
Only the equality layer of the rearrangement bound requires geometry. -/
theorem cost_lower (p : I ≃ I) : 28 ≤ (∑ i, slack i (p i)) + penalty p := by
  by_contra! bad
  have h3v : N (g3 p) = 2 ∨ 10 ≤ N (g3 p) := odd5 _ _ _ _ _
  have h5v : N (g5 p) = 2 ∨ 10 ≤ N (g5 p) := odd3 _ _ _
  have h3lo : 2 ≤ N (g3 p) := by omega
  have h5lo : 2 ≤ N (g5 p) := by omega
  have n2 := N_nonneg (g2 p)
  have n4 := N_nonneg (g4 p)
  have n6 := N_nonneg (g6 p)
  have n7 := N_nonneg (g7 p)
  have n8 := N_nonneg (g8 p)
  unfold penalty at bad
  have qs (i : I) : 0 ≤ slack i (p i) := by have := slack_gap i (p i); omega
  have qall : 0 ≤ ∑ i, slack i (p i) := Finset.sum_nonneg fun i _ => qs i
  have zero (i : I) : slack i (p i) = 0 := by
    have hi : slack i (p i) ≤ ∑ j, slack j (p j) :=
      Finset.single_le_sum (fun j _ => qs j) (Finset.mem_univ i)
    have := slack_gap i (p i)
    omega
  have hc (i : I) : 22 < w i → corner (p i) := (slack_rules _ _ (zero i)).1
  have he (i : I) : 8 < w i → w i < 22 → edge (p i) := (slack_rules _ _ (zero i)).2.1
  have h2 : edge (p 2) := he _ (by decide) (by decide)
  have h3 : edge (p 3) := he _ (by decide) (by decide)
  have h4 : edge (p 4) := he _ (by decide) (by decide)
  have h6 : edge (p 6) := he _ (by decide) (by decide)
  have h8 : edge (p 8) := he _ (by decide) (by decide)
  have h9 : edge (p 9) := he _ (by decide) (by decide)
  have h13 : edge (p 13) := he _ (by decide) (by decide)
  have h7 : corner (p 7) := hc _ (by decide)
  have h11 : corner (p 11) := hc _ (by decide)
  have h15 : corner (p 15) := hc _ (by decide)
  have budget : 4*N (g8 p) + 2*N (g4 p) + 2*N (g6 p) < 16 := by omega
  obtain ⟨_,hopp6,hc6,hP4⟩ := corner_budget (p 7) h7 (p 15) h15
    (p.injective.ne (by decide)) (p 11) h11 (p 3) h3 (p 5) budget
  change 2*N (g4 p) = 8 at hP4
  have hop7 : g7 p = 0 ∨ 24 ≤ 6*N (g7 p) := seven_pair _ _
  have hopp7 : v (p 6)+v (p 13) = 0 := hop7.resolve_right (by omega)
  have c3 : N (g3 p) = 2 := by omega
  have c5 : N (g5 p) = 2 := by omega
  have h14 : edge (p 14) := by
    apply ((slack_rules _ _ (zero 14)).2.2 (by decide)).resolve_right
    apply four_corners (p 7) h7 (p 15) h15 (p.injective.ne (by decide))
      (p 11) h11 (p.injective.ne (by decide)) (p.injective.ne (by decide))
      (p 5) hc6 (p.injective.ne (by decide)) (p.injective.ne (by decide))
      (p.injective.ne (by decide)) (p 14) <;> exact p.injective.ne (by decide)
  have v3 : g3 p = v (p 2) + v (p 8) + v (p 14) := by
    unfold g3
    calc
      _ = (v (p 5) + v (p 11)) + (v (p 2) + v (p 8) + v (p 14)) := by abel
      _ = _ := by rw [hopp6, zero_add]
  have tri3 : N (v (p 2)+v (p 8)+v (p 14)) = 2 := v3 ▸ c3
  apply edge_obstruction (p 6) h6 (p 13) ?_ hopp7 (p 14) ?_ (p 2) ?_
    (p 8) ?_ tri3 (p 4) ?_ (p 9) ?_ c5
  all_goals constructor
  all_goals first | assumption | simp [p.injective.eq_iff]

#print axioms cost_lower
end DelacorteFour
