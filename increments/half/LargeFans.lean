import GridProbability

/-! Odd weights are available well past the size of the palette.
Use every class but one and distribute neighbors almost evenly. -/
namespace OMA.S_half_connected_spanning_subgraphs.Multi
open SimpleGraph Finset Colors Stars
open scoped Classical
variable {n a b d : ℕ} {c : Fin n → Fin a}

theorem tall_fan (h : Wide c b) (hp : 2 ≤ a) (ha : 2 ∣ a)
    (hl : a-1 ≤ d) (hd : d ≤ (a-1)*(b-1)) :
    ∃ S : Finset (Fin n), S.card=d ∧ Odd (weight (Setoid.ker c) S) := by
  let u := a-1
  have hu : 0 < u := by unfold u;omega
  let t := d/u
  let r := d%u
  have hr : r < u := Nat.mod_lt d hu
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hu).mpr (by rw [one_mul];exact hl)
  have hle : t ≤ b-1 := by
    apply Nat.le_of_mul_le_mul_left _ hu
    exact (Nat.mul_div_le d u).trans hd
  have hb : 2 ≤ b := by omega
  have hu' : u ≤ a := by unfold u;omega
  let m := fun i : Fin a => t * initial u i + initial r i
  have hm (i : Fin a) : m i ≤ b := by
    unfold m initial
    split_ifs <;> simp only [mul_one,mul_zero] <;> omega
  have hd' : ∑ i, m i = d := by
    unfold m
    rw [sum_add_distrib,← mul_sum,initial_sum a _ hu',initial_sum a _ (by omega),mul_comm,
      add_comm]
    exact Nat.mod_add_div d u
  obtain ⟨S,hs,hw⟩ := design h m hm
  refine ⟨S,hs.trans hd',?_⟩
  have hh (i : Fin a) : (2:ℕ)^m i + initial u i ≡ 1 [MOD 2] := by
    by_cases hi : i.val < u
    · have hi' : 0 < m i := by
        unfold m initial
        rw [if_pos hi,mul_one]
        omega
      have he : (2:ℕ)^(m i) ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ hi'.ne')
      rw [show initial u i=1 by simp [initial,hi]]
      exact he.add_right 1
    have he : m i = 0 := by simp [m,initial,hi,show ¬i.val < r by omega]
    simp [he,initial,hi,Nat.ModEq]
  have he := sum_mod univ hh
  rw [sum_add_distrib,initial_sum a _ hu',← hw,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at he
  unfold Nat.ModEq u at he
  exact Nat.odd_iff.mpr (by omega)

theorem flexible_fan (h : Wide c b) (hp : 2 ≤ a) (ha : 2 ∣ a) (hb : 3 ≤ b)
    (hl : 2 ≤ d) (hd : d ≤ (a-1)*(b-1)) :
    ∃ S : Finset (Fin n), S.card=d ∧ Odd (weight (Setoid.ker c) S) := by
  by_cases hh : d ≤ a
  · exact unit_fan h hb d hh hl
  exact tall_fan h hp ha (by omega) hd

#print axioms tall_fan
#print axioms flexible_fan
end OMA.S_half_connected_spanning_subgraphs.Multi
