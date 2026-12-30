import FirstTools

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Compare just the fresh arm while leaving the observed prior unchanged.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
noncomputable section

variable {X Y B C : Arm} {i r : ℝ} {h n : ℕ}

lemma Axis.shift_success (o : Assignment X Y r) (e : Axis (h+1) X Y B C i r) :
    p Y * F h C (W Y) ≤ negAvg h C X := by
  have l := e.length
  rw [Nat.cast_succ] at l
  have win : Y.a+1 ≤ C.a := by
    have a := e.good
    unfold lead at a
    rw [e.right] at a
    have p : r*s Y=Y.a := by rw [← o.large,ps]
    linarith only [p,a]
  have u := delayed (B:=C) (h:=h) r o.pos.le o.lt.le o.order o.left o.right
    (by rw [e.right];linarith only [l]) win
  rw [F_swap]
  rw [o.large,← o.small]
  have j : J h (W Y) C ≤ J h (W X) C := max_le_max_right _ u
  exact (mul_le_mul_of_nonneg_left j (p_nonneg X)).trans (by
    rw [← F_swap h C (W X)]; exact F_cost h C X)

theorem move_fresh (o : Assignment X Y r) (e : Axis h X Y B C i r)
    (k : ℕ) (record : Y.a+k=C.a) : J h C X ≤ J h C Y := by
  induction h generalizing B C i k with
  | zero => rw [J,J,G_zero,G_zero,o.small,o.large]
  | succ h ih =>
    have u := ih (e.won o) (k+1) (by
      change Y.a+((k+1:ℕ):ℝ)=C.a+1
      rw [Nat.cast_succ,← add_assoc,record])
    have d : J h (D C) X ≤ J h (D C) Y := by
      rcases le_or_gt r (lead r C) with stay|drop
      · exact ih (e.lost stay) k record
      exact max_le ((e.cross o drop).trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h C Y :=
      add_le_add (mul_le_mul_of_nonneg_left u (p_nonneg C))
        (mul_le_mul_of_nonneg_left d (q_nonneg C))
    have paid := e.shift_success o
    rcases le_or_gt (G h (D Y) C) 0 with weak|act
    · have f : F h C (D Y) = 0 := by rw [F_swap,J,max_eq_right weak]
      have neg : negAvg h C Y ≤ negAvg h C X := by rw [negAvg,f,mul_zero,add_zero];exact paid
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos neg
    have cost := integer_cost h Y C k record act
    rw [← F_swap h C (W Y),← gain_exchange] at cost
    have g : G (h+1) C X ≤ 0 := by
      rw [G_succ]; exact sub_nonpos.mpr (pos.trans (cost.trans paid))
    exact max_le (g.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

/-- Any positive contribution on the observed arm forces a strict sign
at the failure state against the prior of the same origin. -/
lemma observed_defeat (o : Assignment X Y r) (e : Axis (h+1) X Y B C i r)
    (k : ℕ) (record : Y.a+k=C.a) (pos : 0 < G (h+1) C X) :
    G h (D Y) C < 0 := by
  have j : 0 < J (h+1) C Y :=
    (pos.trans_le (le_max_left _ _)).trans_le (move_fresh o e k record)
  have good : 0 < G (h+1) C Y := (lt_max_iff.mp j).resolve_right (lt_irrefl _)
  rw [G_swap] at good
  exact (integer_shift h Y C (by rw [e.right];linarith only [e.count]) k record).trans_lt
    (neg_pos.mp good)

/-- At two or more successes the ordinary signed comparison already suffices. -/
lemma twice_observed (o : Assignment X Y r) (e : Axis h X Y B C i r)
    (k : ℕ) (record : Y.a+k=C.a) (two : 2 ≤ k) : G h C Y ≤ G h B Y := by
  have c : lead r C+r*i=k := by
    rw [lead,e.right]
    have p : r*s Y=Y.a := by rw [← o.large,ps]
    linarith only [record,p]
  have t : (2:ℝ) ≤ k := by exact_mod_cast two
  have room : Room h r C Y := by
    refine ⟨o.pos.le,o.lt.le,e.above,?_,?_⟩
    · rw [e.right];linarith only [e.length,c,t]
    rw [o.right];linarith only [e.length,c,t]
  exact compare room (e.order o) e.same

end
end BerryBuffer
#print axioms BerryBuffer.move_fresh
#print axioms BerryBuffer.observed_defeat
#print axioms BerryBuffer.twice_observed


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The only surviving record contains exactly one success. All four
-- comparisons below are strict. Their simultaneous occurrence is necessary
-- for a counterexample, and has not been shown to be sufficient.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
noncomputable section

variable {X Y B C : Arm} {i r : ℝ} {h n : ℕ}

def ExactFailure (n : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∃ (m i : ℕ) (B C : Arm), m+1+i = n ∧
    B.a=X.a+1 ∧ C.a=Y.a+1 ∧ s B=s X+i ∧ s C=s Y+i ∧ r*i ≤ 1 ∧
    0 < G m (D Y) B ∧ G m (D Y) C < 0 ∧
    0 < G (m+1) C X ∧ 0 < G (m+1) C Y ∧
    p Y * J m (W Y) B < negAvg m Y B

lemma exact_axis (o : Assignment X Y r) (none : ¬ExactFailure n X Y r)
    (j : ℕ) (e : Axis h X Y B C j r) (a : B.a=X.a+1)
    (c : C.a=Y.a+1) (tim : h+j = n) :
    J h C X ≤ J h B Y := by
  induction h generalizing j B C with
  | zero =>
    unfold J
    rw [G_zero,G_zero,o.small,o.large]
    exact max_le_max_right _ (sub_le_sub (mean_order (e.order o) e.same e.above) le_rfl)
  | succ h ih =>
    have u : J h (W C) X ≤ J h (W B) Y := by
      have k : Y.a+(2:ℕ)=(W C).a := by
        change Y.a+(2:ℕ)=C.a+1
        push_cast
        linarith only [c]
      exact (move_fresh o (e.won o) 2 k).trans
        (max_le_max_right _ (twice_observed o (e.won o) 2 k le_rfl))
    have d : J h (D C) X ≤ J h (D B) Y := by
      rcases le_or_gt r (lead r C) with stay|drop
      · have ew := e.lost stay
        rw [← Nat.cast_succ] at ew
        exact ih (j+1) ew a c (by omega)
      exact max_le ((e.cross o drop).trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h B Y :=
      avg_le (p_nonneg C) (p_lt C).le (mean_order (e.order o) e.same e.above) u d (J_order h B Y)
    have neg : p Y * F h B (W Y) ≤ negAvg h C X := by
      rw [o.large,← o.small]
      exact (mul_le_mul_of_nonneg_left (both_observed e o) (p_nonneg X)).trans (F_cost h C X)
    rcases le_or_gt (G h (D Y) B) 0 with weak|strict
    · have f : F h B (D Y) = 0 := by rw [F_swap,J,max_eq_right weak]
      have cost : negAvg h B Y ≤ negAvg h C X := by
        rw [negAvg,f,mul_zero,add_zero]; exact neg
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos cost
    rcases le_or_gt (G (h+1) C X) 0 with weak|live
    · exact max_le (weak.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have ck : Y.a+(1:ℕ)=C.a := by rw [Nat.cast_one,c]
    have high := observed_defeat o e 1 ck live
    have fresh : 0 < J (h+1) C Y :=
      (live.trans_le (le_max_left _ _)).trans_le (move_fresh o e 1 ck)
    have live' : 0 < G (h+1) C Y := (lt_max_iff.mp fresh).resolve_right (lt_irrefl _)
    have good : r*j ≤ 1 := by
      have hp : r*s Y=Y.a := by rw [← o.large,ps]
      have v := e.above
      rw [lead,e.right] at v
      linarith only [hp,v,c]
    apply False.elim
    apply none
    refine ⟨h,j,B,C,tim,a,c,e.left,e.right,good,strict,high,live,live',?_⟩
    rw [← F_swap h B (W Y),← gain_exchange]
    rw [G_succ] at live
    exact (neg.trans_lt (sub_pos.mp live)).trans_le pos

theorem first_exact (o : Assignment X Y r) (bound : r*((h:ℝ)+1) ≤ 2)
    (prev : 0 ≤ G h X Y) (bad : G (h+1) X Y < 0) : ExactFailure (h+1) X Y r := by
  by_contra none
  have v : 0 ≤ G h X (D Y) := prev.trans
    (G_anti h X (B:=D Y) (C:=Y) le_rfl (le_add_of_nonneg_right zero_le_one))
  have e : Axis h X Y (W X) (W Y) 1 r := by
    refine ⟨sW X,sW Y,zero_le_one,?_,?_,?_,?_⟩
    · rw [win,win,o.left,o.right]
    · rw [win,o.right];linarith only [o.lt]
    · rw [win,o.right];linarith
    exact bound
  have a := exact_axis (B:=W X) (C:=W Y) (h:=h) o none 1 (by rwa [Nat.cast_one]) rfl rfl rfl
  apply bad.not_ge
  rw [G_succ,posAvg,negAvg,F_eq h v,mul_zero,add_zero,F_swap,o.small,o.large]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a o.pos.le).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o.lt.le) (J_nonneg _ _ _))))

end
end BerryBuffer
#print axioms BerryBuffer.exact_axis
#print axioms BerryBuffer.first_exact
