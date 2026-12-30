import Kernel30


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Uses the low branch by @JonRad2001, the R3 edge by @chrisneeley, and R3 by
-- @JasonZhu314 following @TommyMaHaoKun. Both R2 steps are from @qixingyiguan.
namespace BerryConnect
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap equal_actions)
noncomputable section

def Full : Prop := ∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d

def g (n : ℕ) (a b c d : ℝ) := pullFirst n a b c d - pullSecond n a b c d

theorem high_iff : Full ↔ OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.H2 := by
  constructor
  · intro h k a b c d ha hb hc hd he hs _ _ _ _
    exact h (k+1) a b c d ha hb hc hd hs.le he.ge
  exact fun h => OMA.R_finance_berry_two_armed_bandit_R3.main OMA.r3_edge
    (OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.main OMA.r3_low h)

/-- A single inequality before deciding whether a first-arm failure changes the action.
It keeps the exact two clipped terms of the rival. -/
theorem decompose (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (o : pullSecond (n+1) a b c d ≤ pullFirst (n+1) a b c d) :
    c/(c+d) * max (-g n a b (c+1) d) 0 + d/(c+d) * max (-g n a b c (d+1)) 0 ≤
    a/(a+b) * max (g n (a+1) b c d) 0 + b/(a+b) * max (g n a (b+1) c d) 0 := by
  have e := sub_nonneg.mpr o
  rw [exchange n a b c d (add_pos ha hb) (add_pos hc hd)] at e
  exact sub_nonneg.mp e

lemma right_success (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (o : pullSecond (n+1) a b c d ≤ pullFirst (n+1) a b c d)
    (right : pullFirst n a b (c+1) d < pullSecond n a b (c+1) d) :
    c/(c+d) * (pullSecond n a b (c+1) d - pullFirst n a b (c+1) d) ≤
    a/(a+b) * (pullFirst n (a+1) b c d - pullSecond n (a+1) b c d) +
      b/(a+b)*max (pullFirst n a (b+1) c d - pullSecond n a (b+1) c d) 0 := by
  have e := decompose n a b c d ha hb hc hd o
  have w := mul_nonneg (show 0 ≤ d/(c+d) by positivity) (le_max_right (-g n a b c (d+1)) 0)
  have u := monotone_gap n a (b+1) (a+1) b c d ha hb hc hd (by linarith) (by linarith)
  have z : 0 ≤ g n (a+1) b c d := by
    by_contra! neg
    have v : g n a (b+1) c d ≤ 0 := le_trans u neg.le
    rw [max_eq_right neg.le,max_eq_right v,mul_zero,mul_zero,add_zero] at e
    have pos := mul_pos (show 0 < c/(c+d) by positivity)
      (lt_of_lt_of_le (show 0 < -g n a b (c+1) d from neg_pos.mpr (sub_neg.mpr right))
        (le_max_left _ 0))
    exact e.not_gt (add_pos_of_pos_of_nonneg pos w)
  rw [max_eq_left z] at e
  have q := (le_add_of_nonneg_right w).trans e
  rw [max_eq_left (show 0 ≤ -g n a b (c+1) d from neg_nonneg.mpr (sub_nonpos.mpr right.le)),
     g,neg_sub] at q
  exact q

theorem both_steps : Full ↔
    OMA.R_finance_berry_two_armed_bandit_R2_H2_R1.H1 ∧
    OMA.R_finance_berry_two_armed_bandit_R2_H2_R1.H2 := by
  constructor
  · intro h
    constructor
    · intro n a b c d _ ha hb hc hd hm he _ win fail
      have z := right_success n a b c d ha hb hc hd (h _ _ _ _ _ ha hb hc hd hm he) win
      rwa [max_eq_right (sub_nonpos.mpr fail),mul_zero,add_zero] at z
    intro n a b c d _ ha hb hc hd hm he _ win fail
    have z := right_success n a b c d ha hb hc hd (h _ _ _ _ _ ha hb hc hd hm he) win
    rw [max_eq_left (sub_nonneg.mpr fail.le)] at z
    exact z.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) le_rfl)
  intro h
  exact OMA.R_finance_berry_two_armed_bandit_R2.main
    OMA.R_finance_berry_two_armed_bandit_R2.bounded_case
    (OMA.R_finance_berry_two_armed_bandit_R2_H2_R1.main h.1 h.2)

theorem low_budget (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (low : ((n:ℝ)+1)*(c/(c+d)) ≤ 1)
    (right : pullFirst n a b (c+1) d < pullSecond n a b (c+1) d) :
    c/(c+d) * (pullSecond n a b (c+1) d - pullFirst n a b (c+1) d) ≤
    a/(a+b) * (pullFirst n (a+1) b c d - pullSecond n (a+1) b c d) +
      b/(a+b)*max (pullFirst n a (b+1) c d - pullSecond n a (b+1) c d) 0 :=
  right_success n a b c d ha hb hc hd
    (BerryLow.uniform_low (n+1) a b c d ha hb hc hd hm he (by rwa [Nat.cast_succ])) right

end
end BerryConnect
#print axioms OMA.r3_edge
#print axioms OMA.r3_low
#print axioms BerryLow.uniform_low
#print axioms BerryConnect.high_iff
#print axioms BerryConnect.both_steps
#print axioms BerryConnect.low_budget


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Uses BerryLow by @JonRad2001 (#405248), including the order and exchange
-- identities of @TommyMaHaoKun and @JasonZhu314. All indices count later pulls.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
noncomputable section

def lead (r : ℝ) (A : Arm) := A.a - r*s A

lemma win (r : ℝ) (A : Arm) : lead r (W A) = lead r A + (1-r) := by
  rw [lead,lead,sW]
  change A.a+1-r*(s A+1)=_
  ring
lemma lose (r : ℝ) (A : Arm) : lead r (D A) = lead r A - r := by
  rw [lead,lead,sD]
  change A.a-r*(s A+1)=_
  ring

/-- A condition on the two histories *before* changing the first mass.
Only the first replacement keeps its centered count. -/
structure Room (h : ℕ) (r : ℝ) (C B : Arm) : Prop where
  zero : 0 ≤ r
  one : r ≤ 1
  above : 0 ≤ lead r C
  mass : r*((h:ℝ) + s B - s C) ≤ 2*lead r C
  other : r*h ≤ lead r C + lead r B
  horizon : r*h ≤ lead r C + 1

variable {h : ℕ} {r : ℝ} {A B C : Arm}

lemma Room.up (e : Room (h+1) r C B) : Room h r (W C) B := by
  have m := e.mass
  have t := e.other
  have n := e.horizon
  rw [Nat.cast_succ] at m t n
  refine ⟨e.zero,e.one,?_,?_,?_,?_⟩
  · rw [win];linarith only [e.above,e.one]
  · rw [win,sW];linarith only [m]
  · rw [win];linarith only [t]
  rw [win];linarith only [n]

lemma Room.left (e : Room (h+1) r C B) (hpos : r ≤ lead r C) :
    Room h r (D C) B := by
  have m := e.mass
  have t := e.other
  have n := e.horizon
  rw [Nat.cast_succ] at m t n
  refine ⟨e.zero,e.one,?_,?_,?_,?_⟩
  · rw [lose];exact sub_nonneg.mpr hpos
  · rw [lose,sD];linarith only [m]
  · rw [lose];linarith only [t]
  rw [lose];linarith only [n]

lemma Room.rival (e : Room (h+1) r C B) :
    Room h r C (W B) ∧ Room h r C (D B) := by
  have m := e.mass
  have t := e.other
  have n := e.horizon
  rw [Nat.cast_succ] at m t n
  have u : r*h ≤ lead r C+1 := by linarith only [n,e.zero]
  constructor
  · refine ⟨e.zero,e.one,e.above,?_,?_,u⟩
    · rw [sW];linarith only [m]
    rw [win];linarith only [t]
  refine ⟨e.zero,e.one,e.above,?_,?_,u⟩
  · rw [sD];linarith only [m]
  rw [lose];linarith only [t]

/-- Even when subsequent failures can invert the means, the first
crossing is on the side where the low-mean theorem makes the clip zero. -/
lemma Room.cross (e : Room (h+1) r C B) (drop : lead r C < r) :
    G h (D C) B ≤ 0 := by
  have m := e.mass
  have t := e.other
  have n := e.horizon
  rw [Nat.cast_succ] at m t n
  have rp := lt_of_le_of_lt e.above drop
  have rr := mul_nonneg e.zero (Nat.cast_nonneg (α:=ℝ) h)
  have ord : s B ≤ s (D C) := by
    rw [sD]
    apply le_of_mul_le_mul_left _ rp
    linarith only [m,rr,drop]
  have lb : r ≤ p B := by
    rw [p,le_div_iff₀ (s_pos B)]
    unfold lead at t drop
    linarith only [t,rr,drop]
  have ub : p (D C) ≤ r := by
    rw [pD,div_le_iff₀ (add_pos (s_pos C) one_pos)]
    unfold lead at drop
    linarith only [drop]
  have ok : p (D C)*h ≤ 1 := by
    linarith only [n,drop,mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α:=ℝ) h)]
  rw [G_swap]
  exact neg_nonpos.mpr (low_gap h ord (ub.trans lb) ok)

lemma mean_order (ho : s A ≤ s C) (he : lead r C = lead r A) (hc : 0 ≤ lead r C) :
    p C ≤ p A := by
  apply (div_le_div_iff₀ (s_pos C) (s_pos A)).mpr
  have z := mul_nonneg hc (sub_nonneg.mpr ho)
  unfold lead at he z
  linarith only [z,congrArg (fun x => x*s C) he]

theorem compare (e : Room h r C B) (ho : s A ≤ s C) (he : lead r C = lead r A) :
    G h C B ≤ G h A B := by
  induction h generalizing A C B with
  | zero =>
    rw [G_zero,G_zero]
    exact sub_le_sub (mean_order ho he e.above) le_rfl
  | succ h ih =>
    have up : J h (W C) B ≤ J h (W A) B :=
      max_le_max_right _ (ih e.up (by rw [sW,sW];linarith) (by rw [win,win,he]))
    have down : J h (D C) B ≤ J h (D A) B := by
      rcases le_or_gt r (lead r C) with high|low
      · exact max_le_max_right _ (ih (e.left high) (by rw [sD,sD];linarith) (by rw [lose,lose,he]))
      exact max_le ((e.cross low).trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    rw [G_succ,G_succ]
    apply sub_le_sub
    · exact avg_le (p_nonneg C) (p_lt C).le (mean_order ho he e.above) up down (J_order h A B)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg (ih e.rival.1 ho he))) (p_nonneg B))
      (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg (ih e.rival.2 ho he))) (q_nonneg B))

theorem delayed {X Y : Arm} (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (o : s X ≤ s Y) (zeroX : lead r X = 0) (zeroY : lead r Y = 0)
    (hm : r*((h:ℝ)+s B-s Y+1) ≤ 2)
    (hw : Y.a+1 ≤ B.a) (hy : s Y ≤ s B) :
    G h (W Y) B ≤ G h (W X) B := by
  have pos := mul_nonneg hr (sub_nonneg.mpr hy)
  have e : Room h r (W Y) B := by
    refine ⟨hr,hr1,?_,?_,?_,?_⟩
    · rw [win,zeroY];linarith
    · rw [win,zeroY,sW];linarith only [hm]
    · rw [win,zeroY]
      unfold lead at zeroY ⊢
      linarith only [hm,zeroY,hw]
    rw [win,zeroY]
    linarith only [hm,pos]
  exact compare e (by rw [sW,sW];linarith) (by rw [win,win,zeroY,zeroX])

theorem pair_wins (h : ℕ) (X Y : Arm) (o : s X ≤ s Y) (he : p X = p Y)
    (bound : p Y*((h:ℝ)+2) ≤ 2) : G h (W Y) (W X) ≤ G h (W X) (W Y) := by
  have x : lead (p Y) X = 0 := by rw [← he,lead,ps,sub_self]
  have y : lead (p Y) Y = 0 := by rw [lead,ps,sub_self]
  have e : Room h (p Y) (W Y) (W X) := by
    refine ⟨p_nonneg Y,(p_lt Y).le,?_,?_,?_,?_⟩
    · rw [win,y];linarith [p_lt Y]
    · rw [win,y,sW,sW];linarith only [bound,mul_nonneg (p_nonneg Y) (sub_nonneg.mpr o)]
    · rw [win,win,x,y];linarith only [bound]
    rw [win,y];linarith only [bound,p_nonneg Y]
  have z := compare (A:=W X) e (by rw [sW,sW];linarith) (by rw [win,win,y,x])
  have w := G_swap h (W X) (W X)
  rw [G_swap h (W X) (W Y)]
  linarith only [z,w]

end
end BerryBuffer
#print axioms BerryBuffer.Room.cross
#print axioms BerryBuffer.compare
#print axioms BerryBuffer.delayed
#print axioms BerryBuffer.pair_wins
