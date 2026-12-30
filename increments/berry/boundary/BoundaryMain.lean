import AtLast
-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Closing LastTest suffices for every real prior in the two-success region.
namespace BerryBuffer
open BerryLow BerryConnect
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3 (H3)
noncomputable section

lemma restore_from_last (test : LastTest) (n : ℕ) (X Y : Arm)
    (ord : s X ≤ s Y) (mean : p Y ≤ p X) (len : p Y*n ≤ 2) : 0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    cases n with
    | zero => rw [G_zero,me,sub_self]
    | succ h =>
      have earlier : 0 ≤ G h U Y := ih h (by omega) U Y o.order me.ge
        ((mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ h)) (p_nonneg Y)).trans len)
      rw [Nat.cast_succ] at len
      by_contra! bad
      obtain ⟨m,i,B,C,time,ba,ca,lb,lc,good,hit,_,_,alive,_⟩ :=
        first_exact o len earlier bad
      have t : (m:ℝ)+1+i=h+1 := by exact_mod_cast time
      have mp : p Y ≤ p B := by
        change p Y ≤ B.a / s B
        rw [le_div_iff₀ (s_pos B),lb,ba]
        have u : p Y*s U=U.a := by rw [← me,ps]
        linarith only [good,u]
      have mass : s (D Y) < s B := by
        by_contra! low
        have before := ih m (by omega) B (D Y) low ((pD_lt Y).le.trans mp)
          ((mul_le_mul (pD_lt Y).le (show (m:ℝ) ≤ h+1 by
             linarith only [t,Nat.cast_nonneg (α:=ℝ) i]) (Nat.cast_nonneg _) (p_nonneg Y)).trans len)
        rw [G_swap] at before
        exact hit.not_ge (neg_nonneg.mp before)
      have inc : Y.a ≤ B.a := by
        rw [← ps Y,← ps B]
        exact mul_le_mul mp (by rw [sD] at mass;linarith) (s_pos Y).le (p_nonneg B)
      have sep : Y.b+1 < B.b := lt_of_not_ge fun low =>
        hit.not_ge (G_bad m (A:=D Y) (B:=B) inc low)
      have row : Row m i 0 (p Y) U Y Y B C := by
        refine ⟨o,rfl,ba,ca,lb,lc,by rw [Nat.cast_zero,add_zero],Nat.zero_le _,inc,sep,good,?_⟩
        rw [Nat.cast_zero,add_zero,t]
        exact len
      have c := hit.trans_le (coupled test row)
      rw [G_swap] at c
      exact (neg_pos.mp c).not_ge alive.le

theorem early_of_last (test : LastTest) (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (bound : (n:ℝ)*(c/(c+d)) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  sub_nonneg.mp (restore_from_last test n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he
    (by rw [mul_comm];exact bound))

theorem last_and_late (test : LastTest) (late : H3) : Full :=
  sliced_iff.mpr ⟨late,early_of_last test⟩

end
end BerryBuffer
#print axioms BerryBuffer.restore_from_last
#print axioms BerryBuffer.early_of_last
#print axioms BerryBuffer.last_and_late
