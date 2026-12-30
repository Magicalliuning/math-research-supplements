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


-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: D. A. Berry (1972), Conjecture B
-- https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- The two-success comparison uses @JonRad2001's potential from #405248.
-- Exchange and coordinate comparisons by @JasonZhu314 after @TommyMaHaoKun.
-- https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry/posterior

namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap equal_actions exchange)

/-- A negative decision with at most two expected successes in the remaining
pulls forces a single failed-arm comparison. The smaller initial mass
has disappeared. The strict last comparison is between success children. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a+b ≤ c+d → c/(c+d) ≤ a/(a+b) → (n:ℝ)*(c/(c+d)) ≤ 2 →
    pullFirst n a b c d < pullSecond n a b c d →
    ∃ (m : ℕ) (x y u v : ℝ), 0 < m ∧ m < n ∧ 1 < x ∧ 0 < y ∧ 0 < u ∧ 0 < v ∧
      x < u ∧ y+1 < v ∧ x/(x+y) ≤ u/(u+v) ∧
      x/(x+y)*((m:ℝ)+1+(u+v-(x+y))) ≤ 2 ∧
      2 < (x-1)*(y+m-1) ∧
      pullSecond m x (y+1) u v < pullFirst m x (y+1) u v ∧
      pullFirst m x y (u+1) v < pullSecond m x y (u+1) v ∧
      x/(x+y)*(pullFirst m (x+1) y u v - pullSecond m (x+1) y u v) <
        u/(u+v)*(pullSecond m x y (u+1) v - pullFirst m x y (u+1) v)

/-- Pay for a rival success when even a failure leaves the first arm
strictly preferable. Only the part outside the terminal estimate is needed. -/
def H2 : Prop :=
  ∀ (m : ℕ) (x y u v : ℝ), 0 < m → 1 < x → 0 < y → 0 < u → 0 < v →
    x < u → y+1 < v → x/(x+y) ≤ u/(u+v) →
    x/(x+y)*((m:ℝ)+1+(u+v-(x+y))) ≤ 2 →
    2 < (x-1)*(y+m-1) →
    pullSecond m x (y+1) u v < pullFirst m x (y+1) u v →
    pullFirst m x y (u+1) v < pullSecond m x y (u+1) v →
    u/(u+v)*(pullSecond m x y (u+1) v - pullFirst m x y (u+1) v) ≤
      x/(x+y)*(pullFirst m (x+1) y u v - pullSecond m (x+1) y u v)

/-- Above two expected successes only the first possible reversal matters.
The failure contribution is retained with its actual coefficient. -/
def H3 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a/(a+b)=c/(c+d) → a+b < c+d → c+d+4 < a+b+((k:ℝ)+1) →
    2 < ((k:ℝ)+1)*(c/(c+d)) →
    pullSecond k a b c d ≤ pullFirst k a b c d →
    pullFirst k a b (c+1) d < pullSecond k a b (c+1) d →
    a*(pullSecond k a b (c+1) d-pullFirst k a b (c+1) d) ≤
      a*(pullFirst k (a+1) b c d-pullSecond k (a+1) b c d) +
      b*max (pullFirst k a (b+1) c d-pullSecond k a (b+1) c d) 0

lemma first_two (lift : H1) (pay : H2) (n : ℕ) (a b c d : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ord : a+b ≤ c+d)
    (he : c/(c+d) ≤ a/(a+b)) (bound : (n:ℝ)*(c/(c+d)) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  by_contra! neg
  obtain ⟨m,x,y,u,v,pos,_,hx,hy,hu,hv,s,t,o,h,l,g,f,bad⟩ :=
    lift n a b c d ha hb hc hd ord he bound neg
  exact bad.not_ge (pay m x y u v pos hx hy hu hv s t o h l g f)

lemma restore (lift : H1) (pay : H2) (late : H3) (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a/(a+b)=c/(c+d)) (ord : a+b < c+d) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  induction n with
  | zero => simpa only [pullFirst,pullSecond,value,mul_zero,add_zero,mul_one] using he.ge
  | succ k ih =>
    rcases le_or_gt (((k:ℝ)+1)*(c/(c+d))) 2 with bnd|large
    · exact first_two lift pay _ _ _ _ _ ha hb hc hd ord.le he.ge (by rwa [Nat.cast_succ])
    rcases le_or_gt (a+b+((k:ℝ)+1)) (c+d+4) with close|wide
    · exact OMA.R_finance_berry_two_armed_bandit_R3.finite_range _ _ _ _ _ ha hb hc hd
        ord.le he.ge (by rwa [Nat.cast_succ])
    have good := monotone_gap k a b (a+1) b c d ha hb hc hd
      (le_add_of_nonneg_right zero_le_one) le_rfl
    have left : 0 ≤ pullFirst k (a+1) b c d - pullSecond k (a+1) b c d :=
      (sub_nonneg.mpr ih).trans good
    have down := monotone_gap k c (d+1) c d a b hc hd ha hb le_rfl (le_add_of_nonneg_right zero_le_one)
    rw [swap_gap k c (d+1) a b,swap_gap k c d a b] at down
    have v : -(pullFirst k a b c (d+1)-pullSecond k a b c (d+1)) ≤ 0 :=
      down.trans (neg_nonpos.mpr (sub_nonneg.mpr ih))
    apply sub_nonneg.mp
    rw [exchange k a b c d (add_pos ha hb) (add_pos hc hd)]
    dsimp only
    rw [max_eq_left left,max_eq_right v,mul_zero,add_zero,← he,sub_nonneg]
    rcases le_or_gt (pullSecond k a b (c+1) d) (pullFirst k a b (c+1) d) with nonneg|bad
    · rw [max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr nonneg)),mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) left)
        (mul_nonneg (by positivity) (le_max_right _ _))
    have paid := late k a b c d ha hb hc hd he ord wide large ih bad
    rw [max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr bad.le)),neg_sub,
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right paid (add_pos ha hb).le

theorem main : H1 → H2 → H3 → OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.H2 := by
  intro lift pay late k a b c d ha hb hc hd he ord _ _ _ _
  exact restore lift pay late (k+1) a b c d ha hb hc hd he ord

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3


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

variable {h : ℕ} {r : ℝ} {A B C : Arm}

lemma Room.up (e : Room (h+1) r C B) : Room h r (W C) B := by
  have m := e.mass
  have t := e.other
  rw [Nat.cast_succ] at m t
  refine ⟨e.zero,e.one,?_,?_,?_⟩
  · rw [win];linarith only [e.above,e.one]
  · rw [win,sW];linarith only [m]
  rw [win];linarith only [t]

lemma Room.left (e : Room (h+1) r C B) (hpos : r ≤ lead r C) :
    Room h r (D C) B := by
  have m := e.mass
  have t := e.other
  rw [Nat.cast_succ] at m t
  refine ⟨e.zero,e.one,?_,?_,?_⟩
  · rw [lose];exact sub_nonneg.mpr hpos
  · rw [lose,sD];linarith only [m]
  rw [lose];linarith only [t]

lemma Room.rival (e : Room (h+1) r C B) :
    Room h r C (W B) ∧ Room h r C (D B) := by
  have m := e.mass
  have t := e.other
  rw [Nat.cast_succ] at m t
  constructor
  · refine ⟨e.zero,e.one,e.above,?_,?_⟩
    · rw [sW];linarith only [m]
    rw [win];linarith only [t]
  refine ⟨e.zero,e.one,e.above,?_,?_⟩
  · rw [sD];linarith only [m]
  rw [lose];linarith only [t]

/-- Even when subsequent failures can invert the means, the first
crossing is on the side where the finite-range theorem makes the clip zero. -/
lemma Room.cross (e : Room (h+1) r C B) (drop : lead r C < r) :
    G h (D C) B ≤ 0 := by
  have m := e.mass
  have t := e.other
  rw [Nat.cast_succ] at m t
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
  have span : s B+h ≤ s (D C)+4 := by
    rw [sD]
    apply le_of_mul_le_mul_left _ rp
    linarith only [m,drop,rp]
  rw [G_swap]
  exact neg_nonpos.mpr (sub_nonneg.mpr
    (OMA.R_finance_berry_two_armed_bandit_R3.finite_range h B.a B.b (D C).a (D C).b
      B.ha B.hb (D C).ha (D C).hb ord (ub.trans lb) span))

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
    (hw : Y.a+1 ≤ B.a) :
    G h (W Y) B ≤ G h (W X) B := by
  have e : Room h r (W Y) B := by
    refine ⟨hr,hr1,?_,?_,?_⟩
    · rw [win,zeroY];linarith
    · rw [win,zeroY,sW];linarith only [hm]
    rw [win,zeroY]
    unfold lead at zeroY ⊢
    linarith only [hm,zeroY,hw]
  exact compare e (by rw [sW,sW];linarith) (by rw [win,win,zeroY,zeroX])

theorem pair_wins (h : ℕ) (X Y : Arm) (o : s X ≤ s Y) (he : p X = p Y)
    (bound : p Y*((h:ℝ)+2) ≤ 2) : G h (W Y) (W X) ≤ G h (W X) (W Y) := by
  have x : lead (p Y) X = 0 := by rw [← he,lead,ps,sub_self]
  have y : lead (p Y) Y = 0 := by rw [lead,ps,sub_self]
  have e : Room h (p Y) (W Y) (W X) := by
    refine ⟨p_nonneg Y,(p_lt Y).le,?_,?_,?_⟩
    · rw [win,y];linarith [p_lt Y]
    · rw [win,y,sW,sW];linarith only [bound,mul_nonneg (p_nonneg Y) (sub_nonneg.mpr o)]
    rw [win,win,x,y];linarith only [bound]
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


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- K, T and their telescoping step are due to @JonRad2001 (#405248).
-- Here the bound on the number of future observations is removed when
-- the success parameter of the first arm is at most one.
namespace BerryBuffer
open BerryLow
noncomputable section

lemma moveD (A : Arm) : p A-p (D A) = p A/(s A+1) := by
  rw [pD]
  have hs := s_pos A
  unfold p
  field_simp
  ring

lemma moveW (A : Arm) : p (W A)-p A = (1-p A)/(s A+1) := by
  rw [pW]
  have hs := s_pos A
  unfold p
  field_simp
  ring

lemma movePair (A : Arm) : p (W A)-p (D A) = 1/(s A+1) := by
  rw [pW,pD,← sub_div]
  simp

/-- A sharper terminal estimate at the kink p(A). -/
lemma neg_zero (A B : Arm) :
    negAvg 0 A B ≤ max (p B-p A) 0 + p A/(s B+1) := by
  have pos := s_pos B
  have h := p_avg B
  have o := p_nonneg B
  have q := q_nonneg B
  have y := p_nonneg A
  have e : negAvg 0 A B =
      p B * max (p (W B)-p A) 0 + (1-p B) * max (p (D B)-p A) 0 := by
    simp only [negAvg,F,G_zero,neg_sub]
  rw [e]
  rcases le_total (p B) (p A) with l|l
  · have low := (pD_lt B).le.trans l
    rw [max_eq_right (sub_nonpos.mpr low),mul_zero,add_zero,max_eq_right (sub_nonpos.mpr l),zero_add]
    have hi : max (p (W B)-p A) 0 ≤ 1/(s B+1) := by
      apply max_le _ (by positivity)
      rw [← movePair B]
      linarith only [low]
    exact (mul_le_mul_of_nonneg_left hi o).trans
      (by rw [← mul_div_assoc,mul_one]; gcongr)
  rw [max_eq_left (sub_nonneg.mpr l), max_eq_left (sub_nonneg.mpr (l.trans (p_ltW B).le))]
  rcases le_total (p A) (p (D B)) with d|d
  · rw [max_eq_left (sub_nonneg.mpr d)]
    linarith only [h,show 0 ≤ p A/(s B+1) by positivity]
  rw [max_eq_right (sub_nonpos.mpr d)]
  have r : p A-p (D B) ≤ p A/(s B+1) := by
    rw [pD,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right l pos.le,ps B]
  have w := mul_le_of_le_one_left (sub_nonneg.mpr d)
    (show 1-p B ≤ 1 by linarith only [o])
  linarith only [h,r,w]

lemma initial_T {A B : Arm} (ha : A.a ≤ 1) (ord : s A ≤ s B) :
    T 0 A B ≤ 0 := by
  have C : p A/(s B+1) ≤ p A/(s A+1) :=
    div_le_div_of_nonneg_left (p_nonneg A) (add_pos (s_pos A) one_pos) (by linarith)
  have d : p B-p (D A) ≤ F 0 (D A) B := by
    rw [F,G_zero,neg_sub];exact le_max_left _ _
  have h : max (p B-p A) 0 ≤ F 0 (D A) B :=
    max_le ((sub_le_sub le_rfl (pD_lt A).le).trans d) (F_nonneg _ _ _)
  have w : p A*(p (W A)-p (D A)) = p A/(s A+1) := by
    rw [movePair,← mul_div_assoc,mul_one]
  unfold T
  rw [wt,if_pos ha,F_J 0 (W A) B,G_zero]
  linarith only [neg_zero A B,C,h,w,mul_le_mul_of_nonneg_left d (p_nonneg A)]

lemma gain_of_T (m : ℕ) {A B : Arm} (ht : T m A B ≤ 0) : gain m A B := by
  rcases le_or_gt (G m (D A) B) 0 with h|h
  · exact gain_weak h
  exact gain_T h ht

lemma keepK {A B : Arm} (ha : A.a ≤ 1) (i : ℕ) (ht : T i A B ≤ 0) : K i A B ≤ 0 := by
  have e : cap i A B = 0 := by rw [cap,if_pos ha]
  exact (K_cap (ht.trans_eq e.symm)).trans_eq e

theorem no_time_limit (m : ℕ) {A B : Arm}
    (ha : A.a ≤ 1) (success : A.a ≤ B.a) (ord : s A ≤ s B) :
    K m A B ≤ 0 ∧ gain m A B := by
  induction m generalizing A B with
  | zero => exact ⟨keepK ha _ (initial_T ha ord),gain_of_T _ (initial_T ha ord)⟩
  | succ m ih =>
    have prev : gain m (D A) B := by
      rcases le_or_gt (s (D A)) (s B) with cmp|cmp
      · exact (ih (A:=D A) (B:=B) ha success cmp).2
      apply gain_weak
      apply G_bad m (show (D (D A)).a ≤ B.a from success)
      change B.b ≤ A.b+1+1
      rw [sD] at cmp
      unfold s at cmp
      linarith only [cmp,success]
    have up := (ih (A:=A) (B:=W B) ha (success.trans (le_add_of_nonneg_right zero_le_one))
      (by rw [sW];linarith only [ord])).1
    have down := (ih (A:=A) (B:=D B) ha success (by rw [sD];linarith only [ord])).1
    have e : Kavg m A B ≤ 0 := by
      unfold Kavg
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (p_nonneg B) up)
        (mul_nonpos_of_nonneg_of_nonpos (q_nonneg B) down)
    have u := (T_le prev).trans (add_nonpos e
      (mul_nonpos_of_nonpos_of_nonneg (coeff A) (J_nonneg m (W (W A)) B)))
    exact ⟨keepK ha _ u,gain_of_T _ u⟩

theorem unit_gain (m : ℕ) {A B : Arm} (ha : A.a ≤ 1) (success : A.a ≤ B.a) :
    gain m A B := by
  rcases le_or_gt (s A) (s B) with cmp|cmp
  · exact (no_time_limit m ha success cmp).2
  apply gain_weak
  apply G_bad m (show (D A).a ≤ B.a from success)
  change B.b ≤ A.b+1
  unfold s at cmp
  linarith only [cmp,success]

end
end BerryBuffer
#print axioms BerryBuffer.neg_zero
#print axioms BerryBuffer.initial_T
#print axioms BerryBuffer.unit_gain


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Positive-part comparison along a single observed arm. The proof uses
-- the finite-range and potential identities of @JonRad2001 (#405248).
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

structure Assignment (X Y : Arm) (r : ℝ) : Prop where
  order : s X ≤ s Y
  small : p X = r
  large : p Y = r

/-- B and C are the posteriors of X and Y with the same observations.
The real parameter i counts observations. At least one success is recorded. -/
structure Axis (h : ℕ) (X Y B C : Arm) (i r : ℝ) : Prop where
  left : s B = s X+i
  right : s C = s Y+i
  count : 0 ≤ i
  same : lead r C = lead r B
  above : 0 ≤ lead r C
  good : 1 ≤ lead r C+r*i
  length : r*((h:ℝ)+i) ≤ 2

variable {h : ℕ} {X Y B C : Arm} {i r : ℝ}

lemma Assignment.pos (o : Assignment X Y r) : 0 < r := o.large ▸ p_pos Y
lemma Assignment.lt (o : Assignment X Y r) : r < 1 := o.large ▸ p_lt Y
lemma Assignment.left (o : Assignment X Y r) : lead r X=0 := by rw [lead,← o.small,ps,sub_self]
lemma Assignment.right (o : Assignment X Y r) : lead r Y=0 := by rw [lead,← o.large,ps,sub_self]

lemma Axis.order (e : Axis h X Y B C i r) (o : Assignment X Y r) : s B ≤ s C := by
  rw [e.left,e.right]
  exact add_le_add o.order le_rfl

lemma Axis.won (e : Axis (h+1) X Y B C i r) (o : Assignment X Y r) :
    Axis h X Y (W B) (W C) (i+1) r := by
  have b := e.length
  rw [Nat.cast_succ] at b
  refine ⟨?_,?_,by linarith only [e.count],?_,?_,?_,?_⟩
  · rw [sW,e.left];ring
  · rw [sW,e.right];ring
  · rw [win,win,e.same]
  · rw [win];linarith only [o.lt,e.above]
  · rw [win];linarith only [e.good]
  linarith only [b]

lemma Axis.lost (e : Axis (h+1) X Y B C i r) (stay : r ≤ lead r C) :
    Axis h X Y (D B) (D C) (i+1) r := by
  have b := e.length
  rw [Nat.cast_succ] at b
  refine ⟨?_,?_,by linarith only [e.count],?_,?_,?_,?_⟩
  · rw [sD,e.left];ring
  · rw [sD,e.right];ring
  · rw [lose,lose,e.same]
  · rw [lose];exact sub_nonneg.mpr stay
  · rw [lose];linarith only [e.good]
  linarith only [b]

lemma Axis.cross (e : Axis (h+1) X Y B C i r) (o : Assignment X Y r)
    (drop : lead r C < r) : G h (D C) X ≤ 0 := by
  have m : s X ≤ s (D C) := by rw [sD,e.right]; linarith only [e.count,o.order]
  have a : p (D C) ≤ r := by
    rw [pD,div_le_iff₀ (add_pos (s_pos C) one_pos)]
    unfold lead at drop
    linarith only [drop]
  have z := e.length
  rw [Nat.cast_succ] at z
  have b : s X+h ≤ s (D C)+4 := by
    rw [sD,e.right]
    apply le_of_mul_le_mul_left _ o.pos
    linarith only [e.good,z,drop,mul_le_mul_of_nonneg_left o.order o.pos.le,o.pos]
  rw [G_swap]
  exact neg_nonpos.mpr (sub_nonneg.mpr
    (OMA.R_finance_berry_two_armed_bandit_R3.finite_range h X.a X.b (D C).a (D C).b
      X.ha X.hb (D C).ha (D C).hb m (a.trans_eq o.small.symm) b))

lemma Axis.success (e : Axis h X Y B C i r) (o : Assignment X Y r) :
    X.a + 1 ≤ B.a := by
  have e1 := e.good
  rw [e.same,lead,e.left] at e1
  have ex : r*s X = X.a := by rw [← o.small,ps]
  linarith only [e1,ex]

/-- Once the opponent has a success, both mass changes can be compared
separately via the lower-mass pair (B,W X). -/
theorem both_observed (e : Axis (h+1) X Y B C i r) (o : Assignment X Y r) :
    F h B (W Y) ≤ F h C (W X) := by
  have u := e.length
  rw [Nat.cast_succ] at u
  have z := mul_le_mul_of_nonneg_left o.order o.pos.le
  have c : Room h r C (W X) := by
    refine ⟨o.pos.le,o.lt.le,e.above,?_,?_⟩
    · rw [sW,e.right]
      linarith only [u,z,e.good]
    rw [win,o.left]
    linarith only [u,e.good]
  have y : Room h r (W Y) B := by
    refine ⟨o.pos.le,o.lt.le,?_,?_,?_⟩
    · rw [win,o.right];linarith only [o.lt]
    · rw [win,o.right,sW,e.left]
      linarith only [u,z]
    rw [win,o.right,← e.same]
    linarith only [u,e.good]
  have lhs := compare (A:=B) c (e.order o) e.same
  have rhs := compare (A:=W X) y (by rw [sW,sW];exact add_le_add o.order le_rfl)
    (by rw [win,win,o.right,o.left])
  rw [G_swap h (W Y) B,G_swap h (W X) B] at rhs
  exact max_le_max_right _ (rhs.trans (neg_le_neg lhs))

def SafeGain (n : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∀ (k : ℕ) (B C : Arm) (i : ℝ), Axis (k+1) X Y B C i r → (k:ℝ)+1+i ≤ n →
    0 < G k (D Y) B → negAvg k Y B ≤ p Y * J k (W Y) B

theorem SafeGain.of_unit (n : ℕ) (o : Assignment X Y r) (small : Y.a ≤ 1) :
    SafeGain n X Y r := by
  intro k B C i e _ pos
  have sb : Y.a ≤ B.a := small.trans (by linarith only [X.ha,e.success o])
  exact gain_cost (unit_gain k small sb) pos

lemma gain_exchange (k : ℕ) (B Y : Arm) : posAvg k B Y = negAvg k Y B := by
  rw [posAvg,negAvg,F_swap,F_swap]

theorem axis_compare {n : ℕ} (o : Assignment X Y r) (safe : SafeGain n X Y r)
    (e : Axis h X Y B C i r) (limit : (h:ℝ)+i ≤ n) :
    J h C X ≤ J h B Y := by
  induction h generalizing B C i with
  | zero =>
    unfold J
    rw [G_zero,G_zero,o.small,o.large]
    exact max_le_max_right _ (sub_le_sub (mean_order (e.order o) e.same e.above) le_rfl)
  | succ h ih =>
    rw [Nat.cast_succ] at limit
    have u := ih (e.won o) (by linarith only [limit])
    have d : J h (D C) X ≤ J h (D B) Y := by
      rcases le_or_gt r (lead r C) with stay|drop
      · exact ih (e.lost stay) (by linarith only [limit])
      exact max_le ((e.cross o drop).trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h B Y :=
      avg_le (p_nonneg C) (p_lt C).le (mean_order (e.order o) e.same e.above) u d (J_order h B Y)
    have neg : p Y * F h B (W Y) ≤ negAvg h C X := by
      rw [o.large,← o.small]
      exact (mul_le_mul_of_nonneg_left (both_observed e o) (p_nonneg X)).trans (F_cost h C X)
    rcases le_or_gt (G h (D Y) B) 0 with nonpos|strict
    · have f : F h B (D Y) = 0 := by rw [F_swap,J,max_eq_right nonpos]
      have cost : negAvg h B Y ≤ negAvg h C X := by
        rw [negAvg,f,mul_zero,add_zero]
        exact neg
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos cost
    have cost := safe h B C i e limit strict
    rw [← F_swap h B (W Y),← gain_exchange] at cost
    have gone : G (h+1) C X ≤ 0 := by rw [G_succ];exact sub_nonpos.mpr (pos.trans (cost.trans neg))
    exact max_le (gone.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

theorem equal_safe (n : ℕ) (o : Assignment X Y r) (safe : SafeGain n X Y r)
    (len : r*n ≤ 2) : 0 ≤ G n X Y := by
  suffices all : ∀ h : ℕ, h ≤ n → 0 ≤ G h X Y from all n le_rfl
  intro h
  induction h with
  | zero => intro _; rw [G_zero,o.small,o.large,sub_self]
  | succ h ih =>
    intro le
    have v : 0 ≤ G h X (D Y) := (ih (by omega)).trans
      (G_anti h X (B:=D Y) (C:=Y) le_rfl (le_add_of_nonneg_right zero_le_one))
    have lim : (h:ℝ)+1 ≤ n := by exact_mod_cast le
    have e : Axis h X Y (W X) (W Y) 1 r := by
      refine ⟨sW X,sW Y,zero_le_one,?_,?_,?_,?_⟩
      · rw [win,win,o.left,o.right]
      · rw [win,o.right];linarith only [o.lt]
      · rw [win,o.right];linarith
      exact (mul_le_mul_of_nonneg_left lim o.pos.le).trans len
    have a := axis_compare o safe e lim
    rw [G_succ,posAvg,negAvg,F_eq h v,mul_zero,add_zero,F_swap,o.small,o.large]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a o.pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o.lt.le) (J_nonneg _ _ _))))

theorem unit_double (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (hc1 : c ≤ 1)
    (len : (n:ℝ)*(c/(c+d)) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let U : Arm := ⟨a,b,ha,hb⟩
  let Y : Arm := ⟨c,d,hc,hd⟩
  obtain ⟨X,hs,hp,xa,xb⟩ := lower_arm (A:=U) (B:=Y) he
  have o : Assignment X Y (p Y) := ⟨hs.le.trans hm,hp,rfl⟩
  exact sub_nonneg.mp ((equal_safe n o (SafeGain.of_unit n o hc1) (by rw [mul_comm]; exact len)).trans
    (G_mono n Y xa xb))

end
end BerryBuffer
#print axioms BerryBuffer.both_observed
#print axioms BerryBuffer.axis_compare
#print axioms BerryBuffer.equal_safe
#print axioms BerryBuffer.unit_double


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Optimize the coefficient of the negative part in JonRad2001's K,T.
namespace BerryBuffer
open BerryLow
noncomputable section

def Lk (m : ℕ) (A B : Arm) :=
  F (m+1) A B - (1+1/s A)*F m (D A) B + p A*F m (W A) B

def Lt (m : ℕ) (A B : Arm) :=
  negAvg m A B - p A*J m (W A) B - (1+1/s A)*F m (D A) B + p A*F m (W A) B

lemma terminal_high {A B : Arm} (high : p A ≤ p B) :
    negAvg 0 A B ≤ p B-p A + (1-p B)*(p A/(s B+1)) := by
  have pos := s_pos B
  have e : negAvg 0 A B =
      p B * max (p (W B)-p A) 0 + (1-p B) * max (p (D B)-p A) 0 := by
    simp only [negAvg,F,G_zero,neg_sub]
  rw [e,max_eq_left (sub_nonneg.mpr (high.trans (p_ltW B).le))]
  rcases le_total (p A) (p (D B)) with d|d
  · rw [max_eq_left (sub_nonneg.mpr d)]
    linarith only [p_avg B,mul_nonneg (q_nonneg B)
      (div_nonneg (p_nonneg A) (add_pos pos one_pos).le)]
  rw [max_eq_right (sub_nonpos.mpr d)]
  have u : p A-p (D B) ≤ p A/(s B+1) := by
    rw [pD,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right high pos.le,ps B]
  linarith only [p_avg B,mul_le_mul_of_nonneg_left u (q_nonneg B)]

lemma upper_term (A : Arm) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (width : (A.a-1)*(A.b-1) ≤ 2) :
    y-p A+(1-y)*(p A/(s A+1))-p A*(p (W A)-y) -
      (1+1/s A)*(y-p (D A)) ≤ 0 := by
  have hs := s_pos A
  have k : s A*(A.a-1)-1 ≤ A.a^2 := by unfold s; linarith only [width]
  have sign : (s A*(A.a-1)-1)*y ≤ A.a^2 :=
    (mul_le_mul_of_nonneg_right k hy).trans (mul_le_of_le_one_right (sq_nonneg _) hy')
  rw [pW,pD]
  unfold p
  field_simp
  linarith only [sign]

lemma start_bound {A B : Arm} (ord : s A ≤ s B) (width : (A.a-1)*(A.b-1) ≤ 2) :
    Lt 0 A B ≤ 0 := by
  have C : p A/(s B+1) ≤ p A/(s A+1) :=
    div_le_div_of_nonneg_left (p_nonneg A) (add_pos (s_pos A) one_pos) (by linarith)
  have d : p B-p (D A) ≤ F 0 (D A) B := by
    rw [F,G_zero,neg_sub];exact le_max_left _ _
  have hs := s_pos A
  unfold Lt
  rw [F_J 0 (W A) B,G_zero]
  rcases le_total (p A) (p B) with o|o
  · linarith only [terminal_high o,upper_term A (p B) (p_nonneg B) (p_lt B).le width,
      mul_le_mul_of_nonneg_left C (q_nonneg B),
      mul_le_mul_of_nonneg_left d (show 0 ≤ 1+1/s A by positivity)]
  have t := neg_zero A B
  rw [max_eq_right (sub_nonpos.mpr o),zero_add] at t
  have w : p A*(p (W A)-p (D A)) = p A/(s A+1) := by
    rw [movePair,← mul_div_assoc,mul_one]
  linarith only [t,C,w,mul_le_mul_of_nonneg_left d (p_nonneg A),
    mul_nonneg (q_nonneg A) (F_nonneg 0 (D A) B),
    mul_nonneg (show 0 ≤ 1/s A by positivity) (F_nonneg 0 (D A) B)]

lemma split_potential (m : ℕ) (A B : Arm) :
    Lt (m+1) A B =
      p B * Lk m A (W B) + (1-p B) * Lk m A (D B) -
      (1+1/s A)*(J (m+1) (D A) B-(1-p (D A))*J m (D (D A)) B) -
      p A*p (W A)*(J m (W (W A)) B-J m (W (D A)) B) := by
  have id : (1+1/s A)*p (D A) = p A := by
    rw [pD];unfold p
    have := s_pos A
    field_simp
  unfold Lt Lk
  rw [F_succ m (D A) B,F_succ m (W A) B]
  unfold posAvg negAvg
  rw [show D (W A)=W (D A) from rfl]
  linear_combination (J m (W (D A)) B)*id

lemma combined {m : ℕ} {A B : Arm} (h : Lt m A B ≤ 0) :
    Lk m A B ≤ 0 ∧ gain m A B := by
  have hs := s_pos A
  constructor
  · rcases le_or_gt 0 (G (m+1) A B) with hg|hg
    · unfold Lk
      rw [F_eq _ hg]
      linarith only [mul_le_mul_of_nonneg_left (F_order m A B) (p_nonneg A),
        mul_nonneg (q_nonneg A) (F_nonneg m (D A) B),
        mul_nonneg (show 0 ≤ 1/s A by positivity) (F_nonneg m (D A) B)]
    unfold Lk
    rw [show F (m+1) A B = -G (m+1) A B from max_eq_left (neg_nonneg.mpr hg.le),G_succ]
    unfold posAvg
    unfold Lt at h
    linarith only [h,mul_nonneg (q_nonneg A) (J_nonneg m (D A) B)]
  rcases le_or_gt (G m (D A) B) 0 with nonpos|pos
  · exact gain_weak nonpos
  unfold Lt at h
  rw [F_eq _ pos.le] at h
  unfold gain
  refine le_trans ?_ (show G (m+1) A B ≤ J (m+1) A B from le_max_left _ _)
  rw [G_succ,posAvg]
  linarith only [h,mul_nonneg (p_nonneg A) (F_nonneg m (W A) B)]

theorem interval_gain (m : ℕ) {A B : Arm} (base : 1 ≤ A.a)
    (success : A.a ≤ B.a) (ord : s A ≤ s B) (width : (A.a-1)*(A.b+m-1) ≤ 2) :
    Lk m A B ≤ 0 ∧ gain m A B := by
  induction m generalizing A B with
  | zero =>
    rw [Nat.cast_zero,add_zero] at width
    exact combined (start_bound ord width)
  | succ m ih =>
    rw [Nat.cast_succ] at width
    have prev : gain m (D A) B := by
      rcases le_or_gt (s (D A)) (s B) with cmp|cmp
      · exact (ih (A:=D A) (B:=B) base success cmp
          (show (A.a-1)*(A.b+1+(m:ℝ)-1) ≤ 2 by linarith only [width])).2
      apply gain_weak
      apply G_bad m (show (D (D A)).a ≤ B.a from success)
      change B.b ≤ A.b+1+1
      rw [sD] at cmp
      unfold s at cmp
      linarith only [cmp,success]
    have lim : (A.a-1)*(A.b+m-1) ≤ 2 := by linarith only [width,base]
    have u := (ih (A:=A) (B:=W B) base (success.trans (le_add_of_nonneg_right zero_le_one))
      (by rw [sW];linarith only [ord]) lim).1
    have v := (ih (A:=A) (B:=D B) base success (by rw [sD];linarith only [ord]) lim).1
    apply combined
    rw [split_potential]
    have hs := s_pos A
    have d := J_order m (W A) B
    rw [show D (W A)=W (D A) from rfl] at d
    unfold gain at prev
    exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr (le_trans
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (p_nonneg B) u)
        (mul_nonpos_of_nonneg_of_nonpos (q_nonneg B) v))
      (mul_nonneg (by positivity) (sub_nonneg.mpr prev))))
      (mul_nonneg (mul_nonneg (p_nonneg A) (p_nonneg (W A))) (sub_nonneg.mpr d)))

end
end BerryBuffer
#print axioms BerryBuffer.start_bound
#print axioms BerryBuffer.split_potential
#print axioms BerryBuffer.interval_gain


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A bound on the two initial parameters of the second arm, not its mass alone.
namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma right_lead {X Y B C : Arm} {i r : ℝ} {h : ℕ}
    (e : Axis h X Y B C i r) (o : Assignment X Y r) : p Y ≤ p B := by
  rw [o.large,p,le_div_iff₀ (s_pos B)]
  exact sub_nonneg.mp (show 0 ≤ lead r B by rw [← e.same];exact e.above)

theorem double_arms (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (len : p Y*n ≤ 2) (width : 1 < Y.a → (Y.a-1)*(Y.b+n-2) ≤ 2) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply equal_safe n o _ len
    rcases le_or_gt Y.a 1 with small|big
    · exact SafeGain.of_unit n o small
    intro k B C i e bound pos
    have kn : k < n := by
      have h : (k:ℝ) < n := by linarith only [bound,e.count]
      exact_mod_cast h
    have cmp := right_lead e o
    have mass : s Y ≤ s B := by
      by_contra! fail
      have m : s B ≤ s (D Y) := by rw [sD];linarith
      have lim : p (D Y)*k ≤ 2 := by
        have kl : (k:ℝ) ≤ n := by exact_mod_cast kn.le
        exact (mul_le_mul (pD_lt Y).le kl (Nat.cast_nonneg _) (p_nonneg Y)).trans len
      have below := ih k kn B (D Y) m ((pD_lt Y).le.trans cmp) lim
        (by
          intro _
          change (Y.a-1)*(Y.b+1+(k:ℝ)-2) ≤ 2
          linarith only [width big,mul_le_mul_of_nonneg_left
            (show (k:ℝ)+1 ≤ n by linarith only [bound,e.count]) (sub_nonneg.mpr big.le)])
      rw [G_swap] at below
      exact pos.not_ge (neg_nonneg.mp below)
    have succeeds : Y.a ≤ B.a := by
      rw [← ps Y,← ps B]
      exact mul_le_mul cmp mass (s_pos Y).le (p_nonneg B)
    have lim : (Y.a-1)*(Y.b+k-1) ≤ 2 := by
      linarith only [width big,mul_le_mul_of_nonneg_left
        (show (k:ℝ)+1 ≤ n by linarith only [bound,e.count]) (sub_nonneg.mpr big.le)]
    exact gain_cost (interval_gain k big.le succeeds mass lim).2 pos

theorem double_real (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (len : (n:ℝ)*(c/(c+d)) ≤ 2) (width : (c-1)*(d+n-2) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have h := double_arms n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he
    (by rw [mul_comm];exact len) (fun _ => width)
  exact sub_nonneg.mp h

theorem widened_example :
    let a : ℝ := 101/100
    let b : ℝ := 49*a
    let c : ℝ := 1011/1000
    let d : ℝ := 49*c
    let n : ℕ := 100
    a/(a+b) = c/(c+d) ∧ a+b<c+d ∧ c+d+4<a+b+n ∧ 1<c ∧
    (n:ℝ)*(c/(c+d))=2 ∧ (c-1)*(d+n-2)<2 ∧ 1<2*n*(a+b) ∧
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,double_real 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end
end BerryBuffer
#print axioms BerryBuffer.double_arms
#print axioms BerryBuffer.double_real
#print axioms BerryBuffer.widened_example


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

def ExceptionAt (n : ℕ) : Prop :=
  ∃ (m : ℕ) (x y u v : ℝ), 0 < m ∧ m < n ∧ 1 < x ∧ 0 < y ∧ 0 < u ∧ 0 < v ∧
    x < u ∧ y+1 < v ∧ x/(x+y) ≤ u/(u+v) ∧
    x/(x+y)*((m:ℝ)+1+(u+v-(x+y))) ≤ 2 ∧
    2 < (x-1)*(y+m-1) ∧
    pullSecond m x (y+1) u v < pullFirst m x (y+1) u v ∧
    pullFirst m x y (u+1) v < pullSecond m x y (u+1) v ∧
    x/(x+y)*(pullFirst m (x+1) y u v - pullSecond m (x+1) y u v) <
      u/(u+v)*(pullSecond m x y (u+1) v - pullFirst m x y (u+1) v)

lemma extract {n k : ℕ} {Y B : Arm} (kn : k < n)
    (cmp : p Y ≤ p B) (mass : s (D Y) < s B)
    (lim : p Y*((k:ℝ)+1+(s B-s Y)) ≤ 2)
    (pos : 0 < G k (D Y) B) (bad : p Y*J k (W Y) B < negAvg k Y B) :
    ExceptionAt n := by
  have kpos : 0 < k := by
    by_contra! e
    have eq : k = 0 := by omega
    rw [eq,G_zero] at pos
    linarith only [pos,cmp,pD_lt Y]
  have ord : s Y < s B := by rw [sD] at mass;linarith
  have wins : Y.a < B.a := by
    rw [← ps,← ps]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left ord (p_pos Y))
      (mul_le_mul_of_nonneg_right cmp (s_pos B).le)
  have losses : Y.b+1 < B.b := by
    by_contra! low
    exact pos.not_ge (G_bad k (A:=D Y) (B:=B) wins.le low)
  have big : 1 < Y.a := by
    by_contra! small
    exact bad.not_ge (gain_cost (unit_gain k small wins.le) pos)
  have width : 2 < (Y.a-1)*(Y.b+k-1) := by
    by_contra! small
    exact bad.not_ge (gain_cost (interval_gain k big.le wins.le ord.le small).2 pos)
  have f : F k Y (D B) = 0 := F_eq k (pos.le.trans (G_fail k Y B))
  rw [negAvg,f,mul_zero,add_zero] at bad
  have opp : G k Y (W B) < 0 := by
    by_contra! ge
    rw [F_eq k ge,mul_zero] at bad
    exact bad.not_ge (mul_nonneg (p_nonneg Y) (J_nonneg _ _ _))
  rw [J_eq _ (pos.le.trans (G_order k Y B)),F,max_eq_left (neg_nonneg.mpr opp.le)] at bad
  unfold G at bad
  rw [neg_sub] at bad
  exact ⟨k,Y.a,Y.b,B.a,B.b,kpos,kn,big,Y.hb,B.ha,B.hb,wins,losses,cmp,lim,width,
    sub_pos.mp pos,sub_neg.mp opp,bad⟩

theorem transfer (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (len : p Y*n ≤ 2) (no : ¬ ExceptionAt n) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply equal_safe n o _ len
    intro k B C i e bound pos
    have kn : k < n := by
      have h : (k:ℝ) < n := by linarith only [bound,e.count]
      exact_mod_cast h
    have cmp := right_lead e o
    have mass : s (D Y) < s B := by
      by_contra! m
      have lim : p (D Y)*k ≤ 2 := by
        have kl : (k:ℝ) ≤ n := by exact_mod_cast kn.le
        exact (mul_le_mul (pD_lt Y).le kl (Nat.cast_nonneg _) (p_nonneg Y)).trans len
      have below := ih k kn B (D Y) m ((pD_lt Y).le.trans cmp) lim (by
        rintro ⟨j,x,y,u,v,hj,jk,tail⟩
        exact no ⟨j,x,y,u,v,hj,jk.trans kn,tail⟩)
      rw [G_swap] at below
      exact pos.not_ge (neg_nonneg.mp below)
    have lim : p Y*((k:ℝ)+1+(s B-s Y)) ≤ 2 := by
      rw [e.left]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [bound,o.order]) (p_nonneg Y)) len
    by_contra! bad
    exact no (extract kn cmp mass lim pos bad)

theorem first_contact : OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.H1 := by
  intro n a b c d ha hb hc hd hs he len neg
  change ExceptionAt n
  by_contra h
  exact neg.not_ge (sub_nonneg.mp (transfer n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hs he
    (by rw [mul_comm];exact len) h))

end
end BerryBuffer
#print axioms BerryBuffer.extract
#print axioms BerryBuffer.transfer
#print axioms BerryBuffer.first_contact
#print axioms OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.main


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A simultaneous propagation of the negative part and a positive margin.
namespace BerryBuffer
open BerryLow
noncomputable section

/-- Comparison after opposing updates. It is used only when arm A has
fewer prior successes and failures and still wins after its own failure. -/
def ContactRule : Prop :=
  ∀ (m : ℕ) (A B : Arm), 1 < A.a → A.a ≤ B.a → A.b+1 < B.b →
    0 < G (m+1) (D A) B →
    A.a * F m (W A) (W B) ≤ F m (D A) (W B)

/-- A compensated form of gain, used for a success followed by a failure. -/
def Strong (n : ℕ) (A B : Arm) :=
  (1-1/s A)*J n (D A) B ≤ J (n+1) A B

def Pair (n : ℕ) : Prop :=
  (∀ A B : Arm, A.a ≤ B.a → s A ≤ s B → gain n A B ∧ Strong n A B) ∧
  (∀ A B : Arm, A.a+1 ≤ B.a → s A ≤ s B → F (n+1) A B ≤ F n (D A) B)

lemma either_factor {n : ℕ} {A B : Arm}
    (e : (1 < A.a → Strong n A B) ∧ (A.a ≤ 1 → gain n A B)) :
    gain n A B ∧ Strong n A B := by
  rcases le_or_gt A.a 1 with small|big
  · have p1 : p A ≤ 1/s A := div_le_div_of_nonneg_right small (s_pos A).le
    exact ⟨e.2 small,(mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl p1) (J_nonneg n (D A) B)).trans (e.2 small)⟩
  have p1 : 1/s A ≤ p A := div_le_div_of_nonneg_right big.le (s_pos A).le
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub le_rfl p1)
    (J_nonneg n (D A) B)).trans (e.1 big),e.1 big⟩

lemma terminal_strong (A B : Arm) (ord : s A ≤ s B) :
    Strong 0 A B := by
  unfold Strong
  rcases le_or_gt (G 0 (D A) B) 0 with low|high
  · rw [show J 0 (D A) B = 0 from max_eq_right low,mul_zero]
    exact J_nonneg _ _ _
  have w := neg_zero A B
  have c : p A/(s B+1) ≤ p A/(s A+1) :=
    div_le_div_of_nonneg_left (p_nonneg A) (add_pos (s_pos A) one_pos) (by linarith)
  have g : p B < p (D A) := sub_pos.mp (show p (D A)-p B > 0 by rwa [← G_zero])
  rw [max_eq_right (sub_nonpos.mpr (g.trans (pD_lt A)).le),zero_add] at w
  have u := mul_le_mul_of_nonneg_left (le_max_left (G 0 (W A) B) 0) (p_nonneg A)
  have f : (1-1/s A)*J 0 (D A) B ≤ J 0 (D A) B := by
    exact mul_le_of_le_one_left (J_nonneg _ _ _)
      (sub_le_self _ (div_nonneg zero_le_one (s_pos A).le))
  apply f.trans
  refine le_trans ?_ (le_max_left _ _)
  rw [G_succ,posAvg,J_eq 0 high.le]
  have pw : p A*(G 0 (W A) B-G 0 (D A) B) = p A/(s A+1) := by
    rw [G_zero,G_zero,sub_sub_sub_cancel_right,movePair,← mul_div_assoc,mul_one]
  unfold J
  linarith only [u,w,c,pw]

lemma neg_exact (n : ℕ) (A B : Arm) :
    F (n+1) A B = max (negAvg n A B-posAvg n A B) 0 := by
  unfold F;rw [G_succ,neg_sub]

lemma neg_mono_step (m : ℕ) (ih : Pair m)
    (A B : Arm) (inc : A.a+1 ≤ B.a) (ord : s A ≤ s B) :
    F (m+2) A B ≤ F (m+1) (D A) B := by
  have neg : negAvg (m+1) A B ≤ negAvg m (D A) B :=
    add_le_add
      (mul_le_mul_of_nonneg_left (ih.2 A (W B) (inc.trans (le_add_of_nonneg_right zero_le_one))
        (by rw [sW];linarith)) (p_nonneg B))
      (mul_le_mul_of_nonneg_left (ih.2 A (D B) inc (by rw [sD];linarith)) (q_nonneg B))
  have good : gain m (D A) B ∧ Strong m (W A) B := by
    rcases le_or_gt (s A+1) (s B) with le|gt
    · exact ⟨(ih.1 (D A) B ((show A.a ≤ A.a+1 by linarith).trans inc) (by rwa [sD])).1,
        (ih.1 (W A) B inc (by rwa [sW])).2⟩
    have f : B.b ≤ A.b := by unfold s at gt;linarith
    have d := G_bad m (A:=D (W A)) (B:=B) inc (show B.b ≤ A.b+1 by linarith)
    refine ⟨gain_weak (G_bad m (A:=D (D A)) (B:=B)
        (show A.a ≤ B.a by linarith) (show B.b ≤ A.b+1+1 by linarith)),?_⟩
    unfold Strong
    rw [show J m (D (W A)) B=0 from max_eq_right d,mul_zero]
    exact J_nonneg _ _ _
  have suc : p (D A)*J m (W (D A)) B ≤ p A * J (m+1) (W A) B := by
    have l := good.2
    unfold Strong at l
    have t := mul_le_mul_of_nonneg_left l (p_nonneg A)
    have e : p A*(1-1/s (W A))=p (D A) := by
      rw [sW,pD]
      have ht := s_pos A
      unfold p
      field_simp
      ring
    rw [← mul_assoc,e,show D (W A)=W (D A) by rfl] at t
    exact t
  have g := good.1
  unfold gain at g
  rw [neg_exact]
  apply max_le _ (F_nonneg _ _ _)
  rw [F_succ m]
  unfold posAvg
  linarith only [neg,suc,g,mul_nonneg (q_nonneg A) (J_nonneg (m+1) (D A) B)]

lemma neg_mono_zero (A B : Arm) (ord : s A ≤ s B) :
    F 1 A B ≤ F 0 (D A) B := by
  have cap := neg_zero A B
  have c : p A/(s B+1) ≤ p A/(s A+1) :=
    div_le_div_of_nonneg_left (p_nonneg A) (add_pos (s_pos A) one_pos) (by linarith)
  rw [neg_exact]
  apply max_le _ (F_nonneg _ _ _)
  have lo : p B - p (D A) ≤ F 0 (D A) B := by
    rw [F,G_zero,neg_sub];exact le_max_left _ _
  have j : p A*(p (W A)-p B) ≤ posAvg 0 A B := by
    exact (mul_le_mul_of_nonneg_left (show p (W A)-p B ≤ J 0 (W A) B by
      rw [J,G_zero];exact le_max_left _ _) (p_nonneg A)).trans
        (le_add_of_nonneg_right (mul_nonneg (q_nonneg A) (J_nonneg 0 (D A) B)))
  rcases le_total (p A) (p B) with l|l
  · rw [max_eq_left (sub_nonneg.mpr l)] at cap
    have y : 0 ≤ posAvg 0 A B := add_nonneg
      (mul_nonneg (p_nonneg A) (J_nonneg 0 (W A) B))
      (mul_nonneg (q_nonneg A) (J_nonneg 0 (D A) B))
    linarith only [cap,c,lo,moveD A,y]
  rw [max_eq_right (sub_nonpos.mpr l),zero_add] at cap
  have z : p A*(p (W A)-p (D A)) = p A/(s A+1) := by
    rw [movePair,← mul_div_assoc,mul_one]
  linarith only [cap,c,j,z,mul_le_mul_of_nonneg_left lo (p_nonneg A),
    mul_nonneg (q_nonneg A) (F_nonneg 0 (D A) B)]

lemma off_Lk {m : ℕ} {A B : Arm} (u : 0 ≤ G (m+1) A B) : Lk m A B ≤ 0 := by
  unfold Lk
  rw [F_eq _ u]
  linarith only [mul_le_mul_of_nonneg_left (F_order m A B) (p_nonneg A),
    mul_nonneg (q_nonneg A) (F_nonneg m (D A) B),
    mul_nonneg (div_nonneg zero_le_one (s_pos A).le) (F_nonneg m (D A) B)]

lemma strong_scale {m : ℕ} {A B : Arm} (big : 1 < A.a)
    (prev : Strong m (D A) B) :
    (p A-1/s A)*J (m+1) (D A) B ≤
      (1+1/s A)*(J (m+1) (D A) B-(1-p (D A))*J m (D (D A)) B) := by
  unfold Strong at prev
  rw [sD] at prev
  have u : 0 < s A+1-A.a := by unfold s;linarith [A.hb]
  have hs := s_pos A
  have T : (1-p (D A))*J m (D (D A)) B ≤
      (s A+1-A.a)/s A * J (m+1) (D A) B := by
    apply le_trans _ (mul_le_mul_of_nonneg_left prev
      (show 0 ≤ (s A+1-A.a)/s A by positivity))
    rw [pD,← mul_assoc]
    apply le_of_eq
    field_simp
    ring
  have w : (p A-1/s A)*J (m+1) (D A) B ≤
      (1+1/s A)*(J (m+1) (D A) B-(s A+1-A.a)/s A * J (m+1) (D A) B) := by
    rw [← one_sub_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (J_nonneg _ _ _)
    rw [p]
    field_simp
    linarith only [big]
  exact w.trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl T) (by positivity))

lemma strong_step (gate : ContactRule) (m : ℕ) (ih : Pair m)
    (A B : Arm) (inc : A.a ≤ B.a) (ord : s A ≤ s B) (big : 1 < A.a) :
    Strong (m+1) A B := by
  unfold Strong
  rcases le_or_gt (G (m+1) (D A) B) 0 with weak|active
  · rw [show J (m+1) (D A) B = 0 from max_eq_right weak,mul_zero]
    exact J_nonneg _ _ _
  have gap : A.b+1 < B.b :=
    lt_of_not_ge (fun le => active.not_ge (G_bad (m+1) (A:=D A) (B:=B) inc le))
  have room : s (D A) ≤ s B := by rw [sD];unfold s;linarith
  have hs := s_pos A
  have off : Lk m A (D B) ≤ 0 := off_Lk (active.le.trans (G_fail (m+1) A B))
  have cost : Lk m A (W B) ≤ 0 := by
    have base := ih.2 A (W B) (show A.a+1 ≤ B.a+1 by linarith) (by rw [sW];linarith)
    have cross := gate m A B big inc gap active
    have w : p A*F m (W A) (W B) ≤ 1/s A*F m (D A) (W B) := by
      rw [p,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right cross hs.le
    unfold Lk
    linarith only [base,w]
  have scaled := strong_scale big (ih.1 (D A) B inc room).2
  have decomp := split_potential m A B
  have q := J_order m (W A) B
  rw [show D (W A)=W (D A) by rfl] at q
  have pen := mul_nonneg (mul_nonneg (p_nonneg A) (p_nonneg (W A))) (sub_nonneg.mpr q)
  have z : Lt (m+1) A B + (p A-1/s A)*J (m+1) (D A) B ≤ 0 := by
    linarith only [decomp,scaled,pen,mul_nonpos_of_nonneg_of_nonpos (p_nonneg B) cost,
      mul_nonpos_of_nonneg_of_nonpos (q_nonneg B) off]
  unfold Lt at z
  rw [F_eq _ active.le] at z
  refine le_trans ?_ (show G (m+2) A B ≤ J (m+2) A B from le_max_left _ _)
  rw [G_succ,posAvg]
  linarith only [z,mul_nonneg (p_nonneg A) (F_nonneg (m+1) (W A) B)]

theorem pair_all (gate : ContactRule) (n : ℕ) : Pair n := by
  induction n with
  | zero =>
    exact ⟨fun A B a h => either_factor ⟨fun _ => terminal_strong A B h,
      fun small => unit_gain 0 small a⟩,fun A B _ h => neg_mono_zero A B h⟩
  | succ n ih =>
    exact ⟨fun A B a h => either_factor ⟨strong_step gate n ih A B a h,
      fun small => unit_gain (n+1) small a⟩,neg_mono_step n ih⟩

theorem gate_double (gate : ContactRule) (n : ℕ) (X Y : Arm)
    (ord : s X ≤ s Y) (he : p Y ≤ p X) (lim : p Y*n ≤ 2) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm he
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply equal_safe n o _ lim
    intro k B C i e bound pos
    have kn : k < n := by
      have h : (k:ℝ) < n := by linarith only [bound,e.count]
      exact_mod_cast h
    have cmp := right_lead e o
    rcases le_total (s Y) (s B) with m|m
    · have inc : Y.a ≤ B.a := by
        rw [← ps Y,← ps B]
        exact mul_le_mul cmp m (s_pos Y).le (p_nonneg B)
      exact gain_cost ((pair_all gate k).1 Y B inc m).1 pos
    have kl : (k:ℝ) ≤ n := by exact_mod_cast kn.le
    have g := ih k kn B (D Y) (by rw [sD];linarith) ((pD_lt Y).le.trans cmp)
      ((mul_le_mul (pD_lt Y).le kl (Nat.cast_nonneg _) (p_nonneg Y)).trans lim)
    rw [G_swap] at g
    exact (pos.not_ge (neg_nonneg.mp g)).elim

end
end BerryBuffer
#print axioms BerryBuffer.strong_scale
#print axioms BerryBuffer.strong_step
#print axioms BerryBuffer.pair_all
#print axioms BerryBuffer.gate_double

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- This guard is separate from the proposed reduction and its first step.
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3 (H1 H2 H3)
open BerryConnect

theorem enough_after_contact (pay : H2) (late : H3) : Full :=
  high_iff.mpr (OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3.main
    BerryBuffer.first_contact pay late)

/-- An actual violation of the late comparison already violates Berry.
The contact criterion, by contrast, is only sufficient. -/
theorem late_necessary (h : Full) : H3 := by
  intro k a b c d ha hb hc hd he ord _ _ _ bad
  have pay := right_success k a b c d ha hb hc hd (h _ _ _ _ _ ha hb hc hd ord.le he.ge) bad
  rw [← he,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div] at pay
  exact (div_le_div_iff_of_pos_right (add_pos ha hb)).mp pay

theorem sliced_iff :
    Full ↔ H3 ∧
      (∀ (n : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
      a+b ≤ c+d → c/(c+d) ≤ a/(a+b) → (n:ℝ)*(c/(c+d)) ≤ 2 →
      pullSecond n a b c d ≤ pullFirst n a b c d) := by
  constructor
  · exact fun full => ⟨late_necessary full,
      fun n a b c d ha hb hc hd hs he _ => full n a b c d ha hb hc hd hs he⟩
  rintro ⟨late,early⟩
  apply high_iff.mpr
  intro k a b c d ha hb hc hd he ord _ _ _ _
  suffices all : ∀ n, pullSecond n a b c d ≤ pullFirst n a b c d from all (k+1)
  intro n
  induction n with
  | zero => simpa only [pullFirst,pullSecond,value,mul_zero,add_zero,mul_one] using he.ge
  | succ j prev =>
    rcases le_or_gt (((j:ℝ)+1)*(c/(c+d))) 2 with h|h
    · exact early _ _ _ _ _ ha hb hc hd ord.le he.ge (by rwa [Nat.cast_succ])
    rcases le_or_gt (a+b+((j:ℝ)+1)) (c+d+4) with close|wide
    · exact OMA.R_finance_berry_two_armed_bandit_R3.finite_range _ _ _ _ _ ha hb hc hd
        ord.le he.ge (by rwa [Nat.cast_succ])
    have good := OMA.R_finance_berry_two_armed_bandit_R3.monotone_gap j a b (a+1) b c d ha hb hc hd
      (le_add_of_nonneg_right zero_le_one) le_rfl
    have left : 0 ≤ pullFirst j (a+1) b c d - pullSecond j (a+1) b c d :=
      (sub_nonneg.mpr prev).trans good
    have down := OMA.R_finance_berry_two_armed_bandit_R3.monotone_gap j c (d+1) c d a b hc hd ha hb le_rfl
      (le_add_of_nonneg_right zero_le_one)
    rw [OMA.R_finance_berry_two_armed_bandit_R3.swap_gap j c (d+1) a b,
        OMA.R_finance_berry_two_armed_bandit_R3.swap_gap j c d a b] at down
    have v : -(pullFirst j a b c (d+1)-pullSecond j a b c (d+1)) ≤ 0 :=
      down.trans (neg_nonpos.mpr (sub_nonneg.mpr prev))
    apply sub_nonneg.mp
    rw [OMA.R_finance_berry_two_armed_bandit_R3.exchange j a b c d (add_pos ha hb) (add_pos hc hd)]
    dsimp only
    rw [max_eq_left left,max_eq_right v,mul_zero,add_zero,← he,sub_nonneg]
    rcases le_or_gt (pullSecond j a b (c+1) d) (pullFirst j a b (c+1) d) with nonneg|bad
    · rw [max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr nonneg)),mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) left)
        (mul_nonneg (by positivity) (le_max_right _ _))
    have w := late j a b c d ha hb hc hd he ord wide h prev bad
    rw [max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr bad.le)),neg_sub,
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right w (add_pos ha hb).le

#print axioms enough_after_contact
#print axioms late_necessary
#print axioms sliced_iff
