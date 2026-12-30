import Net

/-!
Exact one-walker current and energy increments for A402155.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset Compass OMA.S_oeis_a402155

variable {R : ℤ} {n : ℕ}

def posMark (m : ℤ) : ℤ := if 0 < m then 1 else 0
def negMark (m : ℤ) : ℤ := if m < 0 then 1 else 0

theorem centers (bi : Fits R n) (bj : Fits R (n+1)) :
    stream R n (n+1) (-1,0) = negMark (a (n+1)) ∧
    stream R n (n+1) (0,0) = -posMark (a (n+1)) := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  have eq := floor_change bi bj (-1) (by omega) (by omega)
  norm_num at eq
  have b := floor_change bi bj
  have hv := (connect bi bj).1
  unfold negMark posMark
  rcases le_total (a (n+1)) 0 with a|a
  · have t := rightGround hR hv b a
    split_ifs <;> omega
  · have t := leftGround hR hv b a
    split_ifs <;> omega

lemma left_face (hR : 1 ≤ R) : ((-1,0):Pt) ∈ faces R := by simp [faces]; omega
lemma right_face (hR : 1 ≤ R) : ((0,0):Pt) ∈ faces R := by simp [faces]; omega

theorem exact_step (bi : Fits R n) (bj : Fits R (n+1)) :
    energy R (flow (n+1)) - energy R (flow n) =
      2*(c n 0:ℤ) + 1 - 2*posMark (a (n+1)) ∧
    excess R (stream R n (n+1)) = 0 := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  obtain ⟨u,v⟩ := two_time bi bj (left_face hR) (right_face hR)
  obtain ⟨l,r⟩ := centers bi bj
  have d := landing_step n 0
  have z := excess_nonneg R (stream R n (n+1))
  have p : ((↑(n+1):ℤ)-n) = 1 := by omega
  rw [p,l] at u
  rw [p,r] at v
  unfold posMark negMark at *
  split_ifs at * <;> omega

/-- The two central faces give both extrema of the one-walker stream. -/
theorem step_range (bi : Fits R n) (bj : Fits R (n+1)) (p : Pt) (hp : p ∈ faces R) :
    -posMark (a (n+1)) ≤ stream R n (n+1) p ∧
    stream R n (n+1) p ≤ negMark (a (n+1)) := by
  have hR : 1 ≤ R := le_trans (by decide) bi.1
  have u := oscillation bi bj (left_face hR) hp
  have v := oscillation bi bj hp (right_face hR)
  obtain ⟨l,r⟩ := centers bi bj
  have d := landing_step n 0
  have z := excess_nonneg R (stream R n (n+1))
  have q : ((↑(n+1):ℤ)-n) = 1 := by omega
  rw [q,l] at u
  rw [q,r] at v
  unfold posMark negMark at *
  split_ifs at * <;> omega

lemma ends {e : Edge} (he : e ∈ edges R) : e.2 ∈ faces R ∧ edgeTip e ∈ faces R := by
  rcases e with ⟨d,x,y⟩
  cases d <;> simp [edges,hedges,vedges,faces,edgeTip] at he ⊢ <;> omega

lemma outside {u : Pt → ℕ} (hu : Supported R u) {e : Edge} (he : e ∉ edges R) :
    J u e = 0 := by
  have nil (d : Compass) : stake u d e = 0 := by
    rw [stake]
    split
    · rename_i ht
      have a : org e d ∉ verts R := by
        intro h
        have id : incident (org e d) d = e := by
          rcases e with ⟨b,x,y⟩
          cases d <;> simp [along,incident,org,sw,se,nw] at ht ⊢ <;> simp [ht]
        exact he (id ▸ incident_mem h d)
      rw [hu _ a]
      cases d <;> decide
    · rfl
  simp [J,nil]

theorem one_edge (n : ℕ) (e : Edge) :
    |flow (n+1) e - flow n e| ≤ 1 ∧
    (a (n+1) = 0 → flow (n+1) e - flow n e = baseCurrent 1 e) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := large (n+1)
  let R := max b d
  have bi := hb R (le_max_left _ _)
  have bj := hd R (le_max_right _ _)
  by_cases hm : e = direct
  · subst e
    rw [direct_flow,direct_flow,landing_step]
    simp only [baseCurrent,if_true]
    split <;> simp_all
  have em : baseCurrent 1 e = 0 := if_neg hm
  rw [em]
  by_cases h : e ∈ edges R
  · have z := (connect bi bj).2 e h
    rw [baseCurrent,if_neg hm,sub_zero,diff] at z
    obtain ⟨u,v⟩ := ends h
    have l := step_range bi bj _ u
    have r := step_range bi bj _ v
    rw [← z,abs_le]
    unfold posMark negMark at l r
    split_ifs at * <;> omega
  · rw [flow,flow,outside (fits_support bi) h,outside (fits_support bj) h]
    simp

/-- Total energy on the infinite half-plane, defined without choosing a box. -/
def E (n : ℕ) : ℤ := ∑ᶠ e : Edge, (flow n e ^ 2 - bias e * flow n e)

theorem total (b : Fits R n) : E n = energy R (flow n) := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_contra h
  have z : flow n e = 0 := outside (fits_support b) h
  exact he (by simp [z])

theorem increment (n : ℕ) :
    E (n+1) - E n = 2*(c n 0:ℤ) + 1 - 2*posMark (a (n+1)) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := large (n+1)
  have bi := hb (max b d) (le_max_left _ _)
  have bj := hd (max b d) (le_max_right _ _)
  rw [total bi,total bj]
  exact (exact_step bi bj).1

theorem integral (N : ℕ) : E N =
    2*(∑ n ∈ range N, (c n 0:ℤ)) + N - 2*(∑ n ∈ range N, posMark (a (n+1))) := by
  induction N with
  | zero =>
    have z : ∀ v, U 0 v = 0 := by intro v; simp [U,RotorCycles.row,RotorOdometer.stopTime,RotorDepartures.dep]
    have empty (e : Edge) : flow 0 e = 0 := by
      simp [flow,J,stake,z,paid]
    simp [E,empty]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    have := increment n
    omega

end RotorDual
end
#print axioms RotorDual.step_range
#print axioms RotorDual.one_edge
#print axioms RotorDual.increment
#print axioms RotorDual.integral
