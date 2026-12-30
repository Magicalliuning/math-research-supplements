import TwistStep

/-! The bracket is strict even in case of a tie, and only one edge switch
separates the final two settings. -/
namespace OMA.S_half_connected_spanning_subgraphs.Twist

theorem Ladder.bracket {F : Setting → ℝ} {w : ℕ → ℝ} {i : ℕ} {p : ℝ}
    (L : Ladder F w (i+1)) (lo : w 0 / 2 ≤ F 0 - p) (hi : F 0 - p ≤ 3*w 0) :
    ∃ z, Valid z (i+2) ∧ z i < 4 ∧ Valid (move z i 1) (i+2) ∧
      0 < F z - p ∧ F z - p ≤ 9*w i/8 ∧
      0 < p - F (move z i 1) ∧ p - F (move z i 1) ≤ 9*w i/8 := by
  obtain ⟨x,hx,h₁,h₂⟩ := L.iterate (Nat.le_succ i) lo hi
  have hw := L.pos i (Nat.le_succ i)
  obtain ⟨k,hk,hl,hr⟩ := L.first (Nat.le_succ i) hx (show p < F x by linarith) h₂
  let y := move x i k
  have hy : Valid y (i+1) := hx.extend hk.le
  have hyi : y i < 4 := by simpa [y,hx.2 i le_rfl] using hk
  have hy' : Valid (move y i 1) (i+1) := by
    rw [show move y i 1 = move x i (k+1) from move_twice x i k 1]
    exact hx.extend hk
  have ha : p < F y := hl
  have hb : F (move y i 1) ≤ p := by simpa only [y,move_twice] using hr
  obtain ⟨hmin,hmax⟩ := L.step i (Nat.le_succ i) y hy.1 hyi
  rcases hb.lt_or_eq with h|h
  · refine ⟨y,⟨hy.1,fun j hj => hy.2 j (by omega)⟩,hyi,
      ⟨hy'.1,fun j hj => hy'.2 j (by omega)⟩,?_⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · have hf := L.half i (Nat.lt_succ_self i)
    have left := L.step (i+1) le_rfl y hy.1 (by rw [hy.2 _ le_rfl]; decide)
    have right := L.step (i+1) le_rfl (move y i 1) hy'.1
        (by rw [hy'.2 _ le_rfl]; decide)
    refine ⟨move y (i+1) 1,hy.extend (by decide),
      by rw [move_other y 1 (by omega)]; exact hyi,?_⟩
    rw [move_comm y (i+1) i 1 1]
    exact ⟨hy'.extend (by decide),by linarith,by linarith,by linarith,by linarith⟩

#print axioms Ladder.bracket
end OMA.S_half_connected_spanning_subgraphs.Twist
