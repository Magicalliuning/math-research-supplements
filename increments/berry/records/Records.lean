import AllGates




-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

/-- The terminal test can retain the other arm's actual mean, instead of
maximizing over the entire unit interval. -/
lemma terminal_prices {A B : Arm} (ord : s A ≤ s B)
    (sign : (s A*(A.a-1)-1)*p B ≤ A.a^2) : Lt 0 A B ≤ 0 := by
  have C : p A/(s B+1) ≤ p A/(s A+1) :=
    div_le_div_of_nonneg_left (p_nonneg A) (add_pos (s_pos A) one_pos) (by linarith)
  have d : p B-p (D A) ≤ F 0 (D A) B := by
    rw [F,G_zero,neg_sub];exact le_max_left _ _
  have hs := s_pos A
  unfold Lt
  rw [F_J 0 (W A) B,G_zero]
  rcases le_total (p A) (p B) with o|o
  · have main (y : ℝ) (slope : (s A*(A.a-1)-1)*y ≤ A.a^2) :
        y-p A+(1-y)*(p A/(s A+1))-p A*(p (W A)-y) -
        (1+1/s A)*(y-p (D A)) ≤ 0 := by
      rw [pW,pD]
      unfold p
      field_simp
      linarith only [slope]
    linarith only [terminal_high o,main _ sign,mul_le_mul_of_nonneg_left C (q_nonneg B),
      mul_le_mul_of_nonneg_left d (show 0 ≤ 1+1/s A by positivity)]
  have t := neg_zero A B
  rw [max_eq_right (sub_nonpos.mpr o),zero_add] at t
  have w : p A*(p (W A)-p (D A)) = p A/(s A+1) := by
    rw [movePair,← mul_div_assoc,mul_one]
  linarith only [t,C,w,mul_le_mul_of_nonneg_left d (p_nonneg A),
    mul_nonneg (q_nonneg A) (F_nonneg 0 (D A) B),
    mul_nonneg (show 0 ≤ 1/s A by positivity) (F_nonneg 0 (D A) B)]

theorem count_gain (m : ℕ) {A B : Arm} (base : 1 ≤ A.a)
    (success : A.a ≤ B.a) (ord : s A ≤ s B)
    (budget : (A.a-1)*(B.a+m) ≤ A.a^2) :
    Lk m A B ≤ 0 ∧ gain m A B := by
  induction m generalizing A B with
  | zero =>
    rw [Nat.cast_zero,add_zero] at budget
    apply combined
    apply terminal_prices ord
    have inc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ord
      (sub_nonneg.mpr base)) (p_nonneg B)
    linarith only [inc,p_nonneg B,budget,congrArg (fun t => (A.a-1)*t) (ps B)]
  | succ m ih =>
    rw [Nat.cast_succ] at budget
    have lim : (A.a-1)*(B.a+m) ≤ A.a^2 := by linarith only [budget,base]
    have prev : gain m (D A) B := by
      rcases le_or_gt (s (D A)) (s B) with cmp|cmp
      · exact (ih (A:=D A) (B:=B) base success cmp lim).2
      apply gain_weak
      apply G_bad m (show (D (D A)).a ≤ B.a from success)
      change B.b ≤ A.b+1+1
      rw [sD] at cmp
      unfold s at cmp
      linarith only [cmp,success]
    have u := (ih (A:=A) (B:=W B) base (success.trans (le_add_of_nonneg_right zero_le_one))
      (by rw [sW];linarith only [ord])
      (show (A.a-1)*(B.a+1+(m:ℝ)) ≤ A.a^2 by linarith only [budget])).1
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

lemma forced_window {k : ℕ} {A B : Arm}
    (big : 1 < A.a) (mean : p A ≤ p B) (ord : s A ≤ s B)
    (active : 0 < G k (D A) B)
    (bad : p A * J k (W A) B < negAvg k A B) :
    1 < (A.a-1)*((k:ℝ)+(s B-s A)-2) := by
  have inc : A.a ≤ B.a := by
    rw [← ps A,← ps B]
    exact mul_le_mul mean ord (s_pos A).le (p_nonneg B)
  have d : A.b+1 < B.b := by
    by_contra! v
    exact active.not_ge (G_bad k (A:=D A) (B:=B) inc v)
  have price : A.a^2 < (A.a-1)*(B.a+k) :=
    lt_of_not_ge fun paid => bad.not_ge (gain_cost (count_gain k big.le inc ord paid).2 active)
  unfold s
  linarith only [price,mul_lt_mul_of_pos_left d (sub_pos.mpr big)]

theorem count_arms (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (len : p Y*n ≤ 2) (width : 1 < Y.a → (Y.a-1)*((n:ℝ)-3) ≤ 1) :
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
      have kl : (k:ℝ) ≤ n := by exact_mod_cast kn.le
      have lim := (mul_le_mul (pD_lt Y).le kl (Nat.cast_nonneg _) (p_nonneg Y)).trans len
      have below := ih k kn B (D Y) m ((pD_lt Y).le.trans cmp) lim
        (fun _ => show (Y.a-1)*((k:ℝ)-3) ≤ 1 by
          linarith only [width big,mul_le_mul_of_nonneg_left kl (sub_nonneg.mpr big.le)])
      rw [G_swap] at below
      exact pos.not_ge (neg_nonneg.mp below)
    by_contra! bad
    have gap := forced_window big cmp mass pos bad
    have span : (k:ℝ)+(s B-s Y)-2 ≤ (n:ℝ)-3 := by
      rw [e.left]
      linarith only [bound,o.order]
    exact gap.not_ge ((mul_le_mul_of_nonneg_left span (sub_nonneg.mpr big.le)).trans (width big))

theorem count_bound (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (len : (n:ℝ)*(c/(c+d)) ≤ 2) (width : (c-1)*((n:ℝ)-3) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  sub_nonneg.mp (count_arms n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he
    (by rw [mul_comm];exact len) (fun _ => width))

end
end BerryBuffer
#print axioms BerryBuffer.count_gain
#print axioms BerryBuffer.forced_window
#print axioms BerryBuffer.count_bound


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The comparison with matched histories follows @TommyMaHaoKun and
-- @JasonZhu314. The crossing check here requires at least one success
-- already on the moving arm, and handles the remaining two-pull boundary.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le finite_range)
noncomputable section

def Span (n : ℕ) (r : ℝ) := ((n:ℝ)-4)*r ≤ 2 ∨ n ≤ 8

structure Record (X A : Arm) (i k : ℕ) : Prop where
  count : 1 ≤ k
  limit : k ≤ i
  mass : s A = s X+i
  success : A.a = X.a + k

variable {X Y A B C Z : Arm} {i j k l n h : ℕ} {r : ℝ}

lemma Record.first (X : Arm) : Record X (W X) 1 1 := by
  exact ⟨le_rfl,le_rfl,by rw [sW,Nat.cast_one],by simp [W]⟩

lemma Record.up (h : Record X A i k) : Record X (W A) (i+1) (k+1) := by
  refine ⟨Nat.zero_lt_succ _,Nat.succ_le_succ h.limit,?_,?_⟩
  · rw [sW,h.mass,Nat.cast_succ,add_assoc]
  change A.a+1=_
  rw [h.success,Nat.cast_succ,add_assoc]

lemma Record.down (h : Record X A i k) : Record X (D A) (i+1) k :=
  ⟨h.count,by have := h.limit;omega,by rw [sD,h.mass,Nat.cast_succ,add_assoc],h.success⟩

lemma Record.center (h : Record X A i k) (o : p X = r) :
    lead r A = k-r*i := by
  have e : r*s X = X.a := by rw [← o,ps]
  rw [lead,h.mass,h.success]
  linarith only [e]

lemma Record.ge (h : Record X A i k) (o : p X = r) (q : r*i ≤ k) : r ≤ p A := by
  rw [p,le_div_iff₀ (s_pos A)]
  apply sub_nonneg.mp
  change 0 ≤ lead r A
  rw [h.center o]
  exact sub_nonneg.mpr q

lemma Record.lt (h : Record X A i k) (o : p X = r) (q : (k:ℝ) < r*i) : p A < r := by
  rw [p,div_lt_iff₀ (s_pos A)]
  apply sub_neg.mp
  change lead r A < 0
  rw [h.center o]
  exact sub_neg.mpr q

lemma Record.lead_order (o : Assignment X Y r) (left : Record X A i k)
    (right : Record Y C i k) (hi : r*i ≤ k) : p C ≤ p A :=
  mean_order (by rw [left.mass,right.mass];exact add_le_add o.order le_rfl)
    (by rw [left.center o.small,right.center o.large])
    (by rw [right.center o.large];exact sub_nonneg.mpr hi)

lemma two_pulls (x y : Arm) (p0 : p x ≤ p y) (pw : p (W x) ≤ p (W y)) :
    G 1 x y ≤ 0 := by
  have d : J 0 (D x) y = 0 := by
    rw [J,G_zero,max_eq_right (sub_nonpos.mpr ((pD_lt x).le.trans p0))]
  have up : J 0 (W x) y ≤ F 0 x (W y) := by
    rw [J,F,G_zero,G_zero,neg_sub]
    exact max_le_max_right _ (sub_le_sub pw p0)
  have cost := mul_le_mul p0 up (J_nonneg 0 (W x) y) (p_nonneg y)
  rw [G_succ,posAvg,d,mul_zero,add_zero]
  exact sub_nonpos.mpr (cost.trans (F_cost 0 x y))

/-- Integer histories force at most a two-step difference in the number
of failures at the last unresolved crossing. -/
lemma crossing_counts (o : Assignment X Y r) (a : Record Y C i k)
    (b : Record X B j l) (hi : (k:ℝ) < r*i) (hj : r*j ≤ l)
    (t : h+i+j ≤ n) (range : Span n r) :
    h+i+j ≤ 2*i+4 ∧
    (i < j → 0 < h → j-l > i-k → h=1 ∧
      (j=i+2 ∧ l=k+1 ∧ 2*k+1 ≤ i ∨ i=2 ∧ j=5 ∧ k=1 ∧ l=3)) := by
  have k1 := a.count
  have ki := a.limit
  have lj := b.limit
  have klt : k < i := by
    have lt := hi.trans_le (show r*(i:ℝ) ≤ i by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right o.lt.le (Nat.cast_nonneg (α:=ℝ) i))
    exact_mod_cast lt
  have lim : h+i+j < 2*i+4 ∨ (i=2 ∧ h+i+j≤8) := by
    rcases range with e|e
    · left
      have bound : (n:ℝ) < 2*i+4 := by
        apply lt_of_mul_lt_mul_right _ o.pos.le
        have k' : (1:ℝ) ≤ k := by exact_mod_cast k1
        linarith only [hi,e,k']
      have nb : n < 2*i+4 := by exact_mod_cast bound
      omega
    omega
  refine ⟨by omega,?_⟩
  intro ij h1 more
  have lgt : k < l := by
    have lt := hi.trans_le ((mul_le_mul_of_nonneg_left
      (show (i:ℝ) ≤ j by exact_mod_cast ij.le) o.pos.le).trans hj)
    exact_mod_cast lt
  have det : k*j < l*i := by
    have j0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have v : (k:ℝ)*j < l*(i:ℝ) := by
      linarith only [mul_lt_mul_of_pos_right hi j0,mul_le_mul_of_nonneg_right hj
        (Nat.cast_nonneg (α:=ℝ) i)]
    exact_mod_cast v
  by_cases s : j=i+2
  · have e : l=k+1 := by omega
    rw [s,e,Nat.mul_add,Nat.add_mul,one_mul] at det
    omega
  have z : i=2 ∧ j=5 ∧ k=1 ∧ h=1 := by omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := z
  norm_num at det
  omega

lemma shifted_win (o : Assignment X Y r) (a : Record Y C i k)
    (b : Record X B j l) (hj : r*j ≤ l)
    (cases : j=i+2 ∧ l=k+1 ∧ 2*k+1 ≤ i ∨ i=2 ∧ j=5 ∧ k=1 ∧ l=3) :
    p (W C) ≤ p (W B) := by
  have u := o.order
  have ex : X.a=r*s X := by rw [← o.small,ps]
  have ey : Y.a=r*s Y := by rw [← o.large,ps]
  rw [pW,pW,a.mass,b.mass,a.success,b.success,ex,ey,
    div_le_div_iff₀ (by have := s_pos Y; positivity) (by have := s_pos X; positivity)]
  have boost := mul_le_mul_of_nonneg_left u
    (show 0 ≤ (l:ℝ)+1-r*((j:ℝ)+1) by linarith only [hj,o.lt])
  rcases cases with ⟨rfl,rfl,le⟩|⟨rfl,rfl,rfl,rfl⟩
  · push_cast at hj boost ⊢
    have ll : 2*(k:ℝ)+1 ≤ i := by exact_mod_cast le
    have rh : 2*r ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)+2 by positivity)
      linarith only [hj,ll]
    linarith only [boost,ll,mul_le_mul_of_nonneg_right rh (s_pos X).le]
  push_cast at hj boost ⊢
  have rh : 3*r ≤ 2 := by linarith only [hj]
  linarith only [boost,mul_le_mul_of_nonneg_right rh (s_pos X).le]

theorem crossed (o : Assignment X Y r) (a : Record Y C i k) (b : Record X B j l)
    (hi : (k:ℝ) < r*i) (hj : r*j ≤ l) (t : h+i+j ≤ n) (range : Span n r) :
    G h C B ≤ 0 := by
  have order := (a.lt o.large hi).le.trans (b.ge o.small hj)
  obtain ⟨time,limit⟩ := crossing_counts o a b hi hj t range
  rcases le_or_gt (s B) (s C) with mass|mass
  · have short : s B+h ≤ s C+4 := by
      rw [a.mass,b.mass]
      have u : (h:ℝ)+i+j ≤ 2*i+4 := by exact_mod_cast time
      linarith only [u,o.order]
    rw [G_swap]
    exact neg_nonpos.mpr (sub_nonneg.mpr (finite_range h B.a B.b C.a C.b
      B.ha B.hb C.ha C.hb mass order short))
  have ij : i < j := by
    rw [a.mass,b.mass] at mass
    have e : (i:ℝ) < j := by linarith only [mass,o.order]
    exact_mod_cast e
  rcases Nat.eq_zero_or_pos h with rfl|pos
  · rw [G_zero];exact sub_nonpos.mpr order
  rcases le_or_gt (j-l) (i-k) with count|count
  · have w : C.a ≤ B.a := by
      rw [← ps C,← ps B]
      exact mul_le_mul order mass.le (s_pos C).le (p_nonneg B)
    apply G_bad h w
    have ca : C.b = (1-r)*s Y+((i:ℝ)-k) := by
      have one : Y.a=r*s Y := by rw [← o.large,ps]
      have e := a.mass
      change C.a+C.b = s Y+i at e
      linarith only [one,e,a.success]
    have cb : B.b = (1-r)*s X+((j:ℝ)-l) := by
      have one : X.a=r*s X := by rw [← o.small,ps]
      have e := b.mass
      change B.a+B.b = s X+j at e
      linarith only [one,e,b.success]
    rw [ca,cb]
    exact add_le_add (mul_le_mul_of_nonneg_left o.order (sub_nonneg.mpr o.lt.le))
      (by simpa only [Nat.cast_sub a.limit,Nat.cast_sub b.limit] using
        (show ((j-l:ℕ):ℝ) ≤ ((i-k:ℕ):ℝ) by exact_mod_cast count))
  obtain ⟨rfl,cases⟩ := limit ij pos count
  exact two_pulls C B order (shifted_win o a b hj cases)

end
end BerryBuffer
#print axioms BerryBuffer.crossing_counts
#print axioms BerryBuffer.crossed


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le finite_range)
noncomputable section

variable {X Y A B C Z : Arm} {i j k l n h : ℕ} {r : ℝ}

def Legs (n h : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∀ (A C B Z : Arm) (i k j l : ℕ), Record X A i k → Record Y C i k →
    Record X B j l → Record Y Z j l → r*i ≤ k → r*j ≤ l → h+i+j ≤ n →
    G h C B ≤ G h A Z

lemma branch_compare (o : Assignment X Y r) (range : Span n r)
    (ih : Legs n h X Y r)
    (a : Record X A i k) (c : Record Y C i k)
    (b : Record X B j l) (z : Record Y Z j l) (hi : r*i ≤ k) (hj : r*j ≤ l)
    (time : h+1+i+j ≤ n) :
    posAvg h C B ≤ posAvg h A Z := by
  have u : J h (W C) B ≤ J h (W A) Z :=
    max_le_max_right _ (ih _ _ _ _ _ _ _ _ a.up c.up b z
      (by push_cast;linarith only [hi,o.lt]) hj (by omega))
  have d : J h (D C) B ≤ J h (D A) Z := by
    rcases le_or_gt (r*((i+1:ℕ):ℝ)) (k:ℝ) with stay|drop
    · exact max_le_max_right _ (ih _ _ _ _ _ _ _ _ a.down c.down b z stay hj (by omega))
    have zero := crossed o c.down b drop hj (show h+(i+1)+j ≤ n by omega) range
    exact max_le (zero.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
  exact avg_le (p_nonneg C) (p_lt C).le (Record.lead_order o a c hi) u d (J_order _ _ _)

theorem matched (o : Assignment X Y r) (range : Span n r) (h : ℕ) : Legs n h X Y r := by
  induction h with
  | zero =>
    intro A C B Z i k j l a c b z hi hj _
    rw [G_zero,G_zero]
    exact sub_le_sub (Record.lead_order o a c hi) (Record.lead_order o b z hj)
  | succ h ih =>
    intro A C B Z i k j l a c b z hi hj time
    have left := branch_compare o range ih a c b z hi hj time
    have right := branch_compare o range ih b z a c hj hi (by omega)
    rw [G_succ,G_succ,← gain_exchange,← gain_exchange]
    exact sub_le_sub left right

lemma dropped_on_axis (o : Assignment X Y r) (range : Span n r) (c : Record Y C i k)
    (drop : (k:ℝ)<r*i) (time : h+i ≤ n) : G h C X ≤ 0 := by
  have m : s X ≤ s C := by rw [c.mass];linarith only [o.order,Nat.cast_nonneg (α:=ℝ) i]
  have count := c.count
  have lim : h+i ≤ 2*i+4 := by
    rcases range with e|e
    · have t : (n:ℝ) < 2*i+4 := by
        apply lt_of_mul_lt_mul_right _ o.pos.le
        have k' : (1:ℝ) ≤ k := by exact_mod_cast count
        linarith only [drop,e,k']
      have l : n < 2*i+4 := by exact_mod_cast t
      omega
    have i2 : k < i := by
      have a := drop.trans_le (show r*(i:ℝ) ≤ i by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right o.lt.le (Nat.cast_nonneg (α:=ℝ) i))
      exact_mod_cast a
    omega
  have short : s X+h ≤ s C+4 := by
    rw [c.mass]
    have h' : (h:ℝ)+i ≤ 2*i+4 := by exact_mod_cast lim
    linarith only [h',o.order]
  rw [G_swap]
  exact neg_nonpos.mpr (sub_nonneg.mpr (finite_range h X.a X.b C.a C.b X.ha X.hb C.ha C.hb m
    ((c.lt o.large drop).le.trans_eq o.small.symm) short))

def Enough (n : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∀ (m : ℕ) (A : Arm) (i k : ℕ), Record X A i k → r*i ≤ k → m+1+i ≤ n →
    0 < G m (D Y) A → negAvg m Y A ≤ p Y * J m (W Y) A

theorem stair_axis (o : Assignment X Y r) (range : Span n r) (safe : Enough n X Y r)
    (a : Record X A i k) (c : Record Y C i k) (hi : r*i ≤ k) (time : h+i ≤ n) :
    J h C X ≤ J h A Y := by
  induction h generalizing A C i k with
  | zero =>
    unfold J
    rw [G_zero,G_zero,o.small,o.large]
    exact max_le_max_right _ (sub_le_sub (Record.lead_order o a c hi) le_rfl)
  | succ h ih =>
    have u := ih a.up c.up (by push_cast;linarith only [hi,o.lt]) (by omega)
    have d : J h (D C) X ≤ J h (D A) Y := by
      rcases le_or_gt (r*((i+1:ℕ):ℝ)) (k:ℝ) with stay|drop
      · exact ih a.down c.down stay (by omega)
      have v := dropped_on_axis o range c.down drop (show h+(i+1)≤n by omega)
      exact max_le (v.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h A Y :=
      avg_le (p_nonneg C) (p_lt C).le (Record.lead_order o a c hi) u d (J_order h A Y)
    have both := matched o range h _ _ _ _ _ _ _ _ a c (Record.first X) (Record.first Y)
      hi (by simpa using o.lt.le) (by omega)
    have neg : p Y * F h A (W Y) ≤ negAvg h C X := by
      rw [o.large,← o.small]
      exact (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg both))
        (p_nonneg X)).trans (F_cost h C X)
    rcases le_or_gt (G h (D Y) A) 0 with nonpos|strict
    · have f : F h A (D Y) = 0 := by rw [F_swap,J,max_eq_right nonpos]
      have cost : negAvg h A Y ≤ negAvg h C X := by
        rw [negAvg,f,mul_zero,add_zero]
        exact neg
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos cost
    have cost := safe h A i k a hi time strict
    rw [← F_swap h A (W Y),← gain_exchange] at cost
    have gone : G (h+1) C X ≤ 0 := by rw [G_succ];exact sub_nonpos.mpr (pos.trans (cost.trans neg))
    exact max_le (gone.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

theorem stair_prior (o : Assignment X Y r) (range : Span n r) (safe : Enough n X Y r) :
    0 ≤ G n X Y := by
  suffices all : ∀ h : ℕ, h ≤ n → 0 ≤ G h X Y from all n le_rfl
  intro h
  induction h with
  | zero => intro _; rw [G_zero,o.small,o.large,sub_self]
  | succ h ih =>
    intro le
    have v : 0 ≤ G h X (D Y) := (ih (by omega)).trans
      (G_anti h X (B:=D Y) (C:=Y) le_rfl (le_add_of_nonneg_right zero_le_one))
    have a := stair_axis o range safe (Record.first X) (Record.first Y) (by simpa using o.lt.le) le
    rw [G_succ,posAvg,negAvg,F_eq h v,mul_zero,add_zero,F_swap,o.small,o.large]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a o.pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o.lt.le) (J_nonneg _ _ _))))

end
end BerryBuffer
#print axioms BerryBuffer.matched
#print axioms BerryBuffer.stair_prior


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma shorter {n m : ℕ} {q r : ℝ} (e : m < n) (hq : 0 ≤ q) (le : q ≤ r)
    (w : Span n r) : Span m q := by
  rcases w with k | k
  · by_cases u : m ≤ 8
    · exact Or.inr u
    have m4 : 4 ≤ (m:ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
    have l : (m:ℝ) ≤ n := by exact_mod_cast e.le
    left
    exact (mul_le_mul (sub_le_sub l le_rfl) le hq
      (sub_nonneg.mpr (m4.trans l))).trans k
  exact Or.inr (by omega)

/-- At this history the fresh first arm must retain a strict advantage
after failure. Both terminal estimates constrain its success parameter. -/
lemma necessity {n k i w : ℕ} {X Y B : Arm}
    (o : Assignment X Y (p Y)) (b : Record X B i w)
    (good : p Y*i ≤ w) (time : k+1+i ≤ n) (mass : s Y ≤ s B)
    (pos : 0 < G k (D Y) B) (fail : p Y * J k (W Y) B < negAvg k Y B) :
    1 < Y.a ∧ 2 < (Y.a-1)*(Y.b+k-1) ∧ 1 < (Y.a-1)*((n:ℝ)-3) := by
  have p0 := b.ge o.small good
  have inc : Y.a ≤ B.a := by
    rw [← ps Y,← ps B]
    exact mul_le_mul p0 mass (s_pos Y).le (p_nonneg B)
  have big : 1 < Y.a := lt_of_not_ge fun le => fail.not_ge (gain_cost (unit_gain k le inc) pos)
  have width := forced_window big p0 mass pos fail
  have slot : (k:ℝ)+1+i ≤ n := by exact_mod_cast time
  have diff : (k:ℝ)+(s B-s Y)-2 ≤ (n:ℝ)-3 := by
    rw [b.mass];linarith only [slot,o.order]
  exact ⟨big,lt_of_not_ge (fun h => fail.not_ge (gain_cost
    (interval_gain k big.le inc mass h).2 pos)),
    width.trans_le (mul_le_mul_of_nonneg_left diff (sub_nonneg.mpr big.le))⟩

/-- The count constraint and the constraint on failures are both
hereditary when one more failure occurs and one fewer pull is available. -/
theorem prior_window (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (length : Span n (p Y))
    (ok : 1 < Y.a → (Y.a-1)*(Y.b+n-3) ≤ 2 ∨ (Y.a-1)*((n:ℝ)-3) ≤ 1) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply stair_prior o length
    intro k B i w b good time pos
    have ik := b.limit
    have wi := b.count
    have kn : k < n := by omega
    have p0 := b.ge me good
    have kl : (k:ℝ)+2 ≤ n := by exact_mod_cast (show k+2≤n by omega)
    have mass : s Y ≤ s B := by
      by_contra! strict
      have v : s B ≤ s (D Y) := by rw [sD];linarith
      have g := ih k kn B (D Y) v ((pD_lt Y).le.trans p0)
        (shorter kn (p_nonneg _) (pD_lt Y).le length) (by
          intro big
          have c : 1 < Y.a := big
          change (Y.a-1)*(Y.b+1+(k:ℝ)-3) ≤ 2 ∨ (Y.a-1)*((k:ℝ)-3) ≤ 1
          rcases ok c with y|y
          · left
            linarith only [y,mul_le_mul_of_nonneg_left
              (show (k:ℝ)+1 ≤ n by linarith only [kl]) (sub_nonneg.mpr c.le)]
          right
          linarith only [y,mul_le_mul_of_nonneg_left
            (show (k:ℝ) ≤ n by linarith only [kl]) (sub_nonneg.mpr c.le)])
      rw [G_swap] at g
      exact pos.not_ge (neg_nonneg.mp g)
    by_contra! fail
    obtain ⟨big,high,slow⟩ := necessity o b good time mass pos fail
    rcases ok big with v|v
    · linarith only [high,v,mul_le_mul_of_nonneg_left kl (sub_nonneg.mpr big.le)]
    exact slow.not_ge v

theorem wide_choice (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (len : ((n:ℝ)-4)*(c/(c+d)) ≤ 2 ∨ n ≤ 8)
    (budget : c ≤ 1 ∨ (c-1)*(d+n-3) ≤ 2 ∨ (c-1)*((n:ℝ)-3) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  sub_nonneg.mp (prior_window n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he len
    (fun h => budget.resolve_left (not_le_of_gt h)))

theorem example_101 :
    let a : ℝ := 1
    let b : ℝ := 47
    let c : ℝ := 101/100
    let d : ℝ := 47*c
    2 < 100*(c/(c+d)) ∧ 96*(c/(c+d))=2 ∧ 1<c ∧
    a+b<c+d ∧ c+d+4<a+b+100 ∧
    pullSecond 100 a b c d ≤ pullFirst 100 a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,wide_choice 100 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end
end BerryBuffer
#print axioms BerryBuffer.necessity
#print axioms BerryBuffer.prior_window
#print axioms BerryBuffer.wide_choice
#print axioms BerryBuffer.example_101


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The opponent's precise integer record is retained when the original
-- comparison is lost. The failure coefficient is tested only at this point.
namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

def Trace (n : ℕ) (X Y : Arm) : Prop :=
  ∃ (m i k : ℕ) (B : Arm), 2 ≤ m ∧ m+1+i ≤ n ∧ k+2 ≤ i ∧ Record X B i k ∧
    p Y*i ≤ k ∧ Y.a < B.a ∧ Y.b+1 < B.b ∧
    1 < Y.a ∧ 2 < (Y.a-1)*(Y.b+m-1) ∧ 1 < (Y.a-1)*((n:ℝ)-3) ∧
    Y.a^2 < (Y.a-1)*(B.a+m) ∧
    0 < G m (D Y) B ∧ G m Y (W B) < 0 ∧
    p Y * G m (W Y) B < p B * (-G m Y (W B))

lemma no_one {m : ℕ} {A B : Arm} (ord : p A ≤ p B) (hit : 0 < G m (D A) B) :
    2 ≤ m := by
  by_contra! low
  rcases show m=0 ∨ m=1 by omega with rfl|rfl
  · rw [G_zero] at hit
    linarith only [hit,pD_lt A,ord]
  exact hit.not_ge (OMA.R_finance_berry_two_armed_bandit_R3.lost_one A.a A.b B.a B.b
    A.ha A.hb B.ha B.hb ord)

lemma record_loss {i k : ℕ} {X B : Arm} (b : Record X B i k) :
    B.b = X.b+(i:ℝ)-k := by
  have m := b.mass
  unfold s at m
  linarith only [m,b.success]

lemma extract_trace {n m i k : ℕ} {X Y B : Arm}
    (o : Assignment X Y (p Y)) (b : Record X B i k) (good : p Y*i ≤ k)
    (time : m+1+i ≤ n) (mass : s (D Y) < s B)
    (pos : 0 < G m (D Y) B) (fail : p Y*J m (W Y) B < negAvg m Y B) :
    Trace n X Y := by
  have cmp := b.ge o.small good
  have ord : s Y < s B := by rw [sD] at mass;linarith
  have inc : Y.a < B.a := by
    rw [← ps Y,← ps B]
    exact (mul_lt_mul_of_pos_left ord (p_pos Y)).trans_le
      (mul_le_mul_of_nonneg_right cmp (s_pos B).le)
  have v : Y.b+1 < B.b :=
    lt_of_not_ge (fun bad => pos.not_ge (G_bad m (A:=D Y) (B:=B) inc.le bad))
  have prior : X.b ≤ Y.b := by
    have t := mul_le_mul_of_nonneg_left o.order (q_nonneg Y)
    have a : p Y*s X=X.a := by rw [← o.small,ps]
    have y := ps Y
    unfold s at t a y
    linarith only [t,a,y]
  have two : k+2 ≤ i := by
    have t : (k:ℝ)+1 < i := by linarith only [prior,v,record_loss b]
    have h : k+1 < i := by exact_mod_cast t
    omega
  obtain ⟨big,width,small⟩ := necessity o b good time ord.le pos fail
  have extra : Y.a^2 < (Y.a-1)*(B.a+m) :=
    lt_of_not_ge fun h => fail.not_ge (gain_cost (count_gain m big.le inc.le ord.le h).2 pos)
  have f : F m Y (D B) = 0 := F_eq m (pos.le.trans (G_fail m Y B))
  rw [negAvg,f,mul_zero,add_zero] at fail
  have opp : G m Y (W B) < 0 := by
    by_contra! ge
    rw [F_eq m ge,mul_zero] at fail
    exact fail.not_ge (mul_nonneg (p_nonneg Y) (J_nonneg _ _ _))
  rw [J_eq _ (pos.le.trans (G_order m Y B)),F,max_eq_left (neg_nonneg.mpr opp.le)] at fail
  exact ⟨m,i,k,B,no_one cmp pos,time,two,b,good,inc,v,big,width,small,extra,pos,opp,fail⟩

theorem first_trace {n : ℕ} {X Y : Arm} (o : Assignment X Y (p Y)) (len : Span n (p Y))
    (before : ∀ k < n, ∀ A B : Arm, s A ≤ s B → p B ≤ p A → 0 ≤ G k A B)
    (bad : G n X Y < 0) : Trace n X Y := by
  by_contra none
  apply bad.not_ge
  apply stair_prior o len
  intro m B i k b good time pos
  have cmp := b.ge o.small good
  have mass : s (D Y) < s B := by
    by_contra! le
    have g := before m (by omega) B (D Y) le ((pD_lt Y).le.trans cmp)
    rw [G_swap] at g
    exact pos.not_ge (neg_nonneg.mp g)
  by_contra! fail
  exact none (extract_trace o b good time mass pos fail)

end
end BerryBuffer
#print axioms BerryBuffer.no_one
#print axioms BerryBuffer.first_trace

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Earlier one-failure bounds, assembled from the published versions of Bound,
-- Offset, Barrier and Wide in increments/berry. The ambient namespace is local.
namespace BerryWidth
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (symmetric_exchange monotone_gap swap_gap avg_le exchange lost_one)
noncomputable section
abbrev gap (n : ℕ) (a b c d : ℝ) : ℝ :=
  pullFirst n a b c d - pullSecond n a b c d

lemma one_loss {p q t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) :
    q * max ((q*t+1)/(t+1)-p) 0 + (1-q) * max (q*t/(t+1)-p) 0 ≤
      max (q-p) 0 + p*(1-p)/(t+1) := by
  have e : q*((q*t+1)/(t+1)-p) + (1-q)*(q*t/(t+1)-p) = q-p := by
    field_simp
    ring
  have shift : q*t/(t+1) ≤ (q*t+1)/(t+1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have pos : 0 ≤ p*(1-p)/(t+1) := by have := sub_pos.mpr hp1; positivity
  rcases le_or_gt p (q*t/(t+1)) with high | low
  · rw [max_eq_left (sub_nonneg.mpr (high.trans shift)),max_eq_left (sub_nonneg.mpr high),e]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right pos)
  rw [max_eq_right (sub_nonpos.mpr low.le),mul_zero,add_zero]
  rcases le_or_gt ((q*t+1)/(t+1)) p with sm | lg
  · rw [max_eq_right (sub_nonpos.mpr sm),mul_zero]
    exact add_nonneg (le_max_right _ _) pos
  rw [max_eq_left (sub_nonneg.mpr lg.le)]
  rcases le_total q p with u | u
  · rw [max_eq_right (sub_nonpos.mpr u),zero_add, mul_div_assoc]
    exact mul_le_mul u (by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have he := div_mul_cancel₀ (1-p) (show t+1 ≠ 0 by positivity)
      nlinarith only [he,mul_le_mul_of_nonneg_right u ht.le]
      ) (sub_nonneg.mpr lg.le) hp.le
  · rw [max_eq_left (sub_nonneg.mpr u)]
    have hr : (1-q)*(p-q*t/(t+1)) ≤ (1-p)*(p/(t+1)) :=
      mul_le_mul (by linarith) (by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
        nlinarith) (by linarith) (by linarith)
    rw [← mul_div_assoc,mul_comm (1-p)] at hr
    linarith only [e,hr]

lemma first_mart (p s : ℝ) (hs : 0 < s) (q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    max (p-q) 0 ≤ p * max ((p*s+1)/(s+1)-q) 0 + (1-p) * max (p*s/(s+1)-q) 0 := by
  have he : p*((p*s+1)/(s+1)-q) + (1-p)*(p*s/(s+1)-q) = p-q := by
    field_simp
    ring
  have hf := sub_nonneg.mpr hp1
  apply max_le
  · exact he.ge.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hf))
  exact add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hf (le_max_right _ _))

lemma one_bound (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b ≤ c+d) : gap 0 a (b+1) c d ≤ gap 1 a b c d := by
  let p := a/(a+b)
  let q := c/(c+d)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ep : p*(a+b)=a := div_mul_cancel₀ _ (by positivity)
  have eq : q*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  have f := first_mart p (a+b) (by positivity) q hp.le hp1.le
  have g := one_loss (q := q) hp hp1 (add_pos hc hd)
  rw [ep] at f
  rw [eq] at g
  have hg := sub_le_sub f g
  have hv : max (p-q) 0 - max (q-p) 0 = p-q := by
    rcases le_total p q with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]; ring
    rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h')]; ring
  have hm : a/(a+b+1) = p-p/(a+b+1) := by unfold p; field_simp; ring
  have small : p*(1-p)/(c+d+1) ≤ p/(a+b+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [ep,h,hp]
  unfold gap
  rw [symmetric_exchange 0 a b c d (by positivity) (by positivity)]
  simp only [pullFirst,pullSecond,value,mul_one,mul_zero,add_zero]
  rw [show a+1+b=a+b+1 by ring,show a+(b+1)=a+b+1 by ring,
    show c+1+d=c+d+1 by ring,show c+(d+1)=c+d+1 by ring]
  exact le_trans (by linarith only [hv,hm,small] : a/(a+b+1)-q ≤
    max (p-q) 0 - (max (q-p) 0 + p*(1-p)/(c+d+1))) hg

abbrev spread (x s y : ℝ) : ℝ :=
  x * max ((x*s+1)/(s+1)-y) 0 + (1-x)*max (x*s/(s+1)-y) 0

lemma formula (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    gap 1 a b c d = spread (a/(a+b)) (a+b) (c/(c+d)) -
      spread (c/(c+d)) (c+d) (a/(a+b)) := by
  unfold gap spread
  rw [symmetric_exchange 0 a b c d (by positivity) (by positivity)]
  simp only [pullFirst,pullSecond,value,add_zero,mul_zero,mul_one]
  rw [div_mul_cancel₀ a (show a+b ≠ 0 by positivity),div_mul_cancel₀ c (show c+d ≠ 0 by positivity),
    show a+1+b=a+b+1 by ring,show a+(b+1)=a+b+1 by ring,
    show c+1+d=c+d+1 by ring,show c+(d+1)=c+d+1 by ring]

lemma split (x s y : ℝ) (hx : 0 < x) (hs : 0 < s) :
    x-y+(1-x)*max (y-x*s/(s+1)) 0 ≤ spread x s y := by
  have hm : x*((x*s+1)/(s+1)-y)+(1-x)*(x*s/(s+1)-y) = x-y := by field_simp; ring
  have hf : max (x*s/(s+1)-y) 0 = x*s/(s+1)-y+max (y-x*s/(s+1)) 0 := by
    rcases le_total y (x*s/(s+1)) with e | e
    · rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e),add_zero]
    rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e)]; ring
  unfold spread
  rw [hf]
  linarith only [hm,mul_le_mul_of_nonneg_left
    (le_max_left ((x*s+1)/(s+1)-y) 0) hx.le]

lemma below (x s y t : ℝ) (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (hs : 0 < s) (ht : 0 < t) (hle : y ≤ x*s/(s+1))
    (h : (1-x)*s ≤ t+1+y*t) :
    x*s/(s+1)-y ≤ spread x s y - spread y t x := by
  have e : x*s/(s+1) = x-x/(s+1) := by field_simp; ring
  have d : y ≤ x := hle.trans (by rw [e]; linarith [show 0 < x/(s+1) by positivity])
  have ef : y*t/(t+1) ≤ x := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hu : y*((y*t+1)/(t+1)-x) ≤ x/(s+1) := by
    rw [show (y*t+1)/(t+1)-x = (1-x-(x-y)*t)/(t+1) by field_simp; ring,
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hx1.le)
    have h₂ := mul_le_mul_of_nonneg_left (show x/(s+1) ≤ x-y by linarith)
      (show 0 ≤ y*t by positivity)
    have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ x/(s+1) by positivity)
    rw [show x*s/(s+1) = x/(s+1)*s by ring] at h₁
    linarith only [h₁,h₂,h₃]
  have hyb : spread y t x ≤ x/(s+1) := by
    unfold spread
    rw [max_eq_right (sub_nonpos.mpr ef),mul_zero,add_zero]
    rcases le_total ((y*t+1)/(t+1)) x with z | z
    · rw [max_eq_right (sub_nonpos.mpr z),mul_zero]; positivity
    rw [max_eq_left (sub_nonneg.mpr z)]; exact hu
  have f : x-y ≤ spread x s y :=
    (le_max_left _ _).trans (first_mart x s hs y hx.le hx1.le)
  linarith only [e,f,hyb]

lemma above (x s y t : ℝ) (hx : 0 < x) (hx1 : x < 1) (hle : y+y ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (hxy : x ≤ y)
    (h : (1-x)*s ≤ t+1+(1-y)*t) :
    x*s/(s+1)-y ≤ spread x s y - spread y t x := by
  have e : x*s/(s+1) = x-x/(s+1) := by field_simp; ring
  have hy : 0 < y := hx.trans_le hxy
  have hz := sub_pos.mpr hx1
  have tz : 0 < 1-y := by linarith
  have hys : x ≤ (y*t+1)/(t+1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hx1,mul_le_mul_of_nonneg_right hxy ht.le]
  unfold spread
  rw [max_eq_left (sub_nonneg.mpr hys),max_eq_right (sub_nonpos.mpr
    (show x*s/(s+1) ≤ y by rw [e]; linarith [show 0 < x/(s+1) by positivity])),mul_zero,add_zero]
  rcases le_total x (y*t/(t+1)) with he | he
  · rw [max_eq_left (sub_nonneg.mpr he)]
    have hm : y*((y*t+1)/(t+1)-x)+(1-y)*(y*t/(t+1)-x) = y-x := by field_simp; ring
    rw [hm]
    linarith only [e,show 0 ≤ x/(s+1) by positivity,
      mul_nonneg hx.le (le_max_right ((x*s+1)/(s+1)-y) 0)]
  rw [max_eq_right (sub_nonpos.mpr he),mul_zero,add_zero]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left ((x*s+1)/(s+1)-y) 0) hx.le
  have heq : (x*s+1)/(s+1)=x+(1-x)/(s+1) := by field_simp; ring
  have heq' : (y*t+1)/(t+1)=y+(1-y)/(t+1) := by field_simp; ring
  have h₂ : x*(1-x)/(t+1) ≤ (2-x)*(x/(s+1)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc x, mul_comm (2-x) x,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [h,mul_le_mul_of_nonneg_right hxy ht.le]) hx.le
  have h₃ : y*(1-y)/(t+1) ≤ x*(1-x)/(t+1) + (y-x)*(1-x-y) := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ 1-x-y by linarith)) ht.le]
  rw [heq,heq']
  rw [heq] at h₁
  rw [mul_div_assoc] at h₂
  rw [mul_div_assoc, mul_div_assoc] at h₃
  rw [show (1-x)/(s+1) = 1/(s+1)-x/(s+1) by ring] at h₁ ⊢
  rw [show x/(s+1) = x*(1/(s+1)) by ring] at h₁ e h₂ ⊢
  linarith only [e,h₁,h₂,h₃]

lemma middle (x s y t : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hs : 0 < s) (ht : 0 < t) (hxy : y ≤ x) (hlo : x*s/(s+1) ≤ y)
    (h : (1-x)*s ≤ t+1+y*t) (k : (1-x)*s ≤ t+1+(1-x)*t) :
    x*s/(s+1)-y ≤ spread x s y - spread y t x := by
  have e : x*s/(s+1) = x-x/(s+1) := by field_simp; ring
  have ef : y*t/(t+1) ≤ x := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hl := split x s y hx hs
  rw [max_eq_left (sub_nonneg.mpr hlo)] at hl
  have hu : spread y t x ≤ x/(s+1)+(1-x)*(y-x*s/(s+1)) := by
    unfold spread
    rw [max_eq_right (sub_nonpos.mpr ef),mul_zero,add_zero]
    rcases le_total ((y*t+1)/(t+1)) x with z | z
    · rw [max_eq_right (sub_nonpos.mpr z),mul_zero]
      exact add_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    rw [max_eq_left (sub_nonneg.mpr z),
      show (y*t+1)/(t+1)-x = (1-x-(x-y)*t)/(t+1) by field_simp; ring,
      ← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)
    have h₂ := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hlo)
    have he : x*s/(s+1)=x/(s+1)*s := by ring
    have hm := congrArg (fun w => w * ((1-x)*s - (t+1))) e
    linarith only [h₁,h₂,hm,congrArg (fun w => w*(1-x)) he]
  linarith only [hl,hu,e]

abbrev extra (c d : ℝ) : ℝ := min c (max (d-c) 0)

lemma point (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b ≤ c+d+extra c d) : gap 0 a (b+1) c d ≤ gap 1 a b c d := by
  rcases le_or_gt b (c+d) with easy | hard
  · exact one_bound a b c d ha hb hc hd easy
  let x := a/(a+b)
  let y := c/(c+d)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hy : 0 < y := by unfold y; positivity
  have u : x*(a+b)=a := div_mul_cancel₀ _ (by positivity)
  have v : y*(c+d)=c := div_mul_cancel₀ _ (by positivity)
  have hm : extra c d ≤ c := min_le_left _ _
  have hn : extra c d ≤ d := (min_le_right _ _).trans (max_le (by linarith) hd.le)
  have hdc : c ≤ d := by
    by_contra! hcd
    have hxz : extra c d ≤ 0 := (min_le_right _ _).trans (max_le (by linarith) le_rfl)
    linarith
  have yh : y+y ≤ 1 := by
    unfold y
    rw [← add_div,div_le_one (by positivity)]
    linarith
  have he : gap 0 a (b+1) c d = x*(a+b)/(a+b+1)-y := by
    simp only [gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,u]
    rw [show a+(b+1) = a+b+1 by ring]
  rw [he, formula a b c d ha hb hc hd]
  rcases le_total x y with ge | le
  · exact above x (a+b) y (c+d) hx hx1 yh (by positivity) (by positivity) ge (by linarith)
  rcases le_total y (x*(a+b)/(a+b+1)) with lo | hi
  · exact below x (a+b) y (c+d) hx hx1 hy (by positivity) (by positivity) lo (by linarith)
  have hxy : (x-y)*(c+d) ≤ 1 := by
    have m := (div_le_iff₀ (by positivity : 0 < a+b+1)).mp hi
    nlinarith only [m, mul_le_mul_of_nonneg_left (show c+d ≤ a+b by linarith)
      (sub_nonneg.mpr le), le,hx1]
  exact middle x (a+b) y (c+d) hx hx1 (by positivity) (by positivity) le hi
    (by linarith) (by linarith)

lemma positive_point (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b ≤ c+d+1+c) :
    max (gap 0 a (b+1) c d) 0 ≤ max (gap 1 a b c d) 0 := by
  rcases le_or_gt (gap 0 a (b+1) c d) 0 with neg | pos
  · rw [max_eq_right neg]; exact le_max_right _ _
  have x := div_mul_cancel₀ a (show a+b ≠ 0 by positivity)
  have y := div_mul_cancel₀ c (show c+d ≠ 0 by positivity)
  apply max_le_max_right
  rw [formula _ _ _ _ ha hb hc hd]
  simp only [gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,
    show a+(b+1)=a+b+1 by ring] at pos ⊢
  have hbnd := below (a/(a+b)) (a+b) (c/(c+d)) (c+d) (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
    (by positivity) (by positivity) (by rw [x]; exact (sub_pos.mp pos).le)
    (by linarith)
  rw [x] at hbnd
  exact hbnd

lemma passage (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x : gap n (a+1) (b+1) c d ≤ gap (n+1) (a+1) b c d)
    (y : max (gap n a (b+1+1) c d) 0 ≤ max (gap (n+1) a (b+1) c d) 0)
    (u : gap n a (b+1) (c+1) d ≤ gap (n+1) a b (c+1) d)
    (v : gap n a (b+1) c (d+1) ≤ gap (n+1) a b c (d+1)) :
    gap (n+1) a (b+1) c d ≤ gap (n+2) a b c d := by
  unfold gap
  rw [exchange n _ _ _ _ (by positivity) (by positivity),
      exchange (n+1) a b c d (by positivity) (by positivity)]
  dsimp only
  apply sub_le_sub
  · rw [show b/(a+b) = 1-a/(a+b) by field_simp; ring,
        show (b+1)/(a+(b+1)) = 1-a/(a+(b+1)) by field_simp; ring]
    exact avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
      (max_le_max_right _ x) y (max_le_max_right _
        (monotone_gap _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith)))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg u)) (by positivity))
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg v)) (by positivity))

lemma clipped_passage (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x : max (gap n (a+1) (b+1) c d) 0 ≤ max (gap (n+1) (a+1) b c d) 0)
    (y : max (gap n a (b+1+1) c d) 0 ≤ max (gap (n+1) a (b+1) c d) 0)
    (u : gap n a (b+1) (c+1) d ≤ gap (n+1) a b (c+1) d)
    (v : gap n a (b+1) c (d+1) ≤ gap (n+1) a b c (d+1)) :
    gap (n+1) a (b+1) c d ≤ gap (n+2) a b c d := by
  unfold gap
  rw [exchange n _ _ _ _ (by positivity) (by positivity),
      exchange (n+1) a b c d (by positivity) (by positivity)]
  dsimp only
  apply sub_le_sub
  · rw [show b/(a+b) = 1-a/(a+b) by field_simp; ring,
        show (b+1)/(a+(b+1)) = 1-a/(a+(b+1)) by field_simp; ring]
    exact avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
      x y (max_le_max_right _
        (monotone_gap _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith)))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg u)) (by positivity))
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg v)) (by positivity))

lemma extra_one (c d : ℝ) : extra c d ≤ extra (c+1) d + 1 := by
  unfold extra
  rw [← min_add_add_right]
  exact le_min (by linarith [min_le_left c (max (d-c) 0)])
    ((min_le_right _ _).trans (max_le
      (by linarith [le_max_left (d-(c+1)) (0:ℝ)])
      (by linarith [le_max_right (d-(c+1)) (0:ℝ)])))

lemma extra_two (c d : ℝ) : extra c d ≤ extra c (d+1) :=
  min_le_min le_rfl (max_le_max_right _ (by linarith))

theorem wide (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+extra c d) : gap n a (b+1) c d ≤ gap (n+1) a b c d := by
  induction n generalizing a b c d with
  | zero => exact point a b c d ha hb hc hd (by simpa using h)
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact passage n a b c d ha hb hc hd
      (ih (a+1) b c d (by positivity) hb hc hd (by linarith))
      (max_le_max_right _ (ih a (b+1) c d ha (by positivity) hc hd (by linarith)))
      (ih a b (c+1) d ha hb (by positivity) hd (by linarith))
      (ih a b c (d+1) ha hb hc (by positivity) (by linarith))

theorem plus (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+1+extra c d) :
    max (gap n a (b+1) c d) 0 ≤ max (gap (n+1) a b c d) 0 := by
  induction n generalizing a b with
  | zero => exact positive_point a b c d ha hb hc hd (by norm_num at h; linarith [show extra c d ≤ c from min_le_left _ _])
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact max_le_max_right _ (clipped_passage n a b c d ha hb hc hd
      (ih (a+1) b (by positivity) hb (by linarith))
      (ih a (b+1) ha (by positivity) (by linarith))
      (wide n a b (c+1) d ha hb (by positivity) hd (by linarith))
      (wide n a b c (d+1) ha hb hc (by positivity) (by linarith)))

theorem strong (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hne : n ≠ 0) (h : b+n ≤ c+d+1+extra c d) :
    gap n a (b+1) c d ≤ gap (n+1) a b c d := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Nat.cast_succ] at h
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact clipped_passage n a b c d ha hb hc hd
      (plus n (a+1) b c d (by positivity) hb hc hd (by linarith))
      (plus n a (b+1) c d ha (by positivity) hc hd (by linarith))
      (wide n a b (c+1) d ha hb (by positivity) hd (by linarith))
      (wide n a b c (d+1) ha hb hc (by positivity) (by linarith))

theorem plus_two (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b+n ≤ c+d+2+extra c d) (hm : a/(a+b) ≤ c/(c+d)) :
    max (gap n a (b+1) c d) 0 ≤ max (gap (n+1) a b c d) 0 := by
  induction n generalizing b with
  | zero =>
    have hl : gap 0 a (b+1) c d ≤ 0 := by
      have m := monotone_gap 0 a (b+1) a b c d ha hb hc hd le_rfl (by linarith)
      exact m.trans (by simpa [pullFirst,pullSecond,value] using hm)
    rw [max_eq_right hl]
    exact le_max_right _ _
  | succ n ih =>
    rw [Nat.cast_succ] at h
    by_cases hn : n = 0
    · subst n
      have hz : gap 1 a (b+1) c d ≤ 0 := lost_one a b c d ha hb hc hd hm
      exact max_le (hz.trans (le_max_right _ _)) (le_max_right _ _)
    apply max_le_max_right
    have h₁ : extra c d ≤ extra (c+1) d + 1 := extra_one _ _
    have h₂ : extra c d ≤ extra c (d+1) := extra_two _ _
    exact clipped_passage n a b c d ha hb hc hd
      (plus n (a+1) b c d (by positivity) hb hc hd (by linarith))
      (ih (b+1) (by positivity) (by linarith)
        ((div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)).trans hm))
      (strong n a b (c+1) d ha hb (by positivity) hd hn (by linarith))
      (strong n a b c (d+1) ha hb hc (by positivity) hn (by linarith))

end
end BerryWidth
#print axioms BerryWidth.plus_two


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

/-- The retained amount constrains the horizon of any bad first failure. -/
lemma late_only {A B : Arm} {m : ℕ} (ord : p A ≤ p B)
    (pos : 0 < G m (D A) B) (fail : p A*J m (W A) B < negAvg m A B) :
    s B + 2 + BerryWidth.extra B.a B.b < A.b + m := by
  by_contra! short
  have z : J m (D A) B ≤ J (m+1) A B :=
    BerryWidth.plus_two m A.a A.b B.a B.b A.ha A.hb B.ha B.hb short ord
  have g : gain m A B := (mul_le_of_le_one_left (J_nonneg m (D A) B)
    (sub_le_self _ (p_nonneg A))).trans z
  exact fail.not_ge (gain_cost g pos)

/-- Too few observations restrict both the charge and the horizon.
In particular an obstruction with m+1+i ≤ n requires n > Y.a+9. -/
lemma long_only {n m i k : ℕ} {X Y B : Arm}
    (o : Assignment X Y (p Y)) (b : Record X B i k) (good : p Y*i ≤ k)
    (time : m+1+i ≤ n) (big : 1 < Y.a)
    (inc : Y.a < B.a) (v : Y.b+1 < B.b) (two : k+2 ≤ i)
    (late : s B + 2 + BerryWidth.extra B.a B.b < Y.b + m) :
    Y.a+9 < n := by
  have tim : (m:ℝ)+1+i ≤ n := by exact_mod_cast time
  have extra : 0 ≤ BerryWidth.extra B.a B.b :=
    le_min B.ha.le (le_max_right _ _)
  have hp := b.count
  have low : B.a + 3 + BerryWidth.extra B.a B.b < m := by
    unfold s at late
    linarith only [v,late]
  by_cases many : 5 ≤ i
  · have i5 : (5:ℝ) ≤ i := by exact_mod_cast many
    linarith only [low,extra,i5,inc,tim]
  have ey : p Y*s Y=Y.a := ps Y
  have ex : p Y*s X=X.a := by rw [← o.small,ps]
  unfold s at ey ex
  have u := b.success
  have w := record_loss b
  rcases (show (i=3 ∧ k=1) ∨ (i=4 ∧ k=1) ∨ (i=4 ∧ k=2) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · push_cast at tim u w good
    have a : Y.a+1/2 < B.a := by
      have d : Y.b-X.b < 1 := by linarith only [v,w]
      have bnd : Y.a-X.a < 1/2 := by
        apply lt_of_mul_lt_mul_left _ (q_nonneg Y)
        linarith only [ey,ex,good,mul_lt_mul_of_pos_left d (p_pos Y)]
      linarith only [bnd,u]
    have z : 2*B.a ≤ B.b := by
      linarith only [u,w,ex,good,mul_le_mul_of_nonneg_right good (add_pos X.ha X.hb).le]
    have e : BerryWidth.extra B.a B.b=B.a := min_eq_left ((by linarith only [z] :
      B.a ≤ B.b-B.a).trans (le_max_left _ _))
    linarith only [low,e,a,big,tim]
  · push_cast at tim u w good
    have z : 2*B.a ≤ B.b := by
      linarith only [u,w,ex,mul_le_mul_of_nonneg_right good (add_pos X.ha X.hb).le,X.ha]
    have e : BerryWidth.extra B.a B.b=B.a := min_eq_left ((by linarith only [z] :
      B.a ≤ B.b-B.a).trans (le_max_left _ _))
    linarith only [low,e,inc,big,tim]
  push_cast at tim u w good
  have a : Y.a+1 < B.a := by
    have d : Y.b-X.b < 1 := by linarith only [v,w]
    have bnd : Y.a-X.a < 1 := by
      apply lt_of_mul_lt_mul_left _ (q_nonneg Y)
      linarith only [ey,ex,good,mul_lt_mul_of_pos_left d (p_pos Y)]
    linarith only [bnd,u]
  linarith only [low,extra,a,tim]

theorem enlarged (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (length : Span n (p Y))
    (region : 1 < Y.a → Y.a+9 < n →
      (Y.a-1)*(Y.b+n-5) ≤ 2 ∨ (Y.a-1)*((n:ℝ)-3) ≤ 1) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply stair_prior o length
    intro m B i k b good time pos
    have kn : m < n := by omega
    have kl : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1≤n by omega)
    have cmp := b.ge me good
    have mass : s (D Y) < s B := by
      by_contra! le
      have g := ih m kn B (D Y) le ((pD_lt Y).le.trans cmp)
        (shorter kn (p_nonneg _) (pD_lt Y).le length) (by
          intro high l
          have c : 1 < Y.a := high
          have y : Y.a+9 < m := l
          change (Y.a-1)*(Y.b+1+(m:ℝ)-5) ≤ 2 ∨ (Y.a-1)*((m:ℝ)-3) ≤ 1
          rcases region c (by linarith only [y,kl]) with e|e
          · left;linarith only [e,mul_le_mul_of_nonneg_left kl (sub_nonneg.mpr c.le)]
          right
          linarith only [e,mul_le_mul_of_nonneg_left
            (show (m:ℝ) ≤ n by linarith only [kl]) (sub_nonneg.mpr c.le)])
      rw [G_swap] at g
      exact pos.not_ge (neg_nonneg.mp g)
    by_contra! bad
    have late := late_only cmp pos bad
    have sb : s Y ≤ s B := by rw [sD] at mass; linarith
    have inc : Y.a < B.a := by
      rw [← ps Y,← ps B]
      have lp : s Y < s B := by rw [sD] at mass; linarith
      exact (mul_lt_mul_of_pos_left lp (p_pos Y)).trans_le
        (mul_le_mul_of_nonneg_right cmp (s_pos B).le)
    have v : Y.b+1 < B.b :=
      lt_of_not_ge (fun h => pos.not_ge (G_bad m (A:=D Y) (B:=B) inc.le h))
    have prior : U.b ≤ Y.b := by
      have t := mul_le_mul_of_nonneg_left o.order (q_nonneg Y)
      have a : p Y*s U=U.a := by rw [← o.small,ps]
      have y := ps Y
      unfold s at t a y
      linarith only [t,a,y]
    have two : k+2 ≤ i := by
      have t : (k:ℝ)+1 < i := by linarith only [prior,v,record_loss b]
      have h : k+1 < i := by exact_mod_cast t
      omega
    obtain ⟨big,width,small⟩ := necessity o b good time sb pos bad
    have lo := long_only o b good time big inc v two late
    rcases region big lo with win|cnt
    · have u := b.count
      have e : (m:ℝ)+4 ≤ n := by exact_mod_cast (show m+4 ≤ n by omega)
      linarith only [win,width,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr big.le)]
    exact small.not_ge cnt

theorem expanded_real (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (len : ((n:ℝ)-4)*(c/(c+d)) ≤ 2 ∨ n ≤ 8)
    (scope : n ≤ 10 ∨ c ≤ 1 ∨ (n:ℝ) ≤ c+9 ∨ (c-1)*(d+n-5) ≤ 2 ∨
      (c-1)*((n:ℝ)-3) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply sub_nonneg.mp
  refine enlarged n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he len ?_
  intro c1 lo
  change 1 < c at c1
  change c+9 < n at lo
  rcases scope with s|s|s|s
  · have t : (n:ℝ) ≤ 10 := by exact_mod_cast s
    linarith
  · exact (c1.not_ge s).elim
  · exact (lo.not_ge s).elim
  exact s

theorem nine_pulls (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (hn : n ≤ 8) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  expanded_real n a b c d ha hb hc hd hm he (Or.inr hn) (Or.inl (by omega))

end
end BerryBuffer
#print axioms BerryBuffer.late_only
#print axioms BerryBuffer.long_only
#print axioms BerryBuffer.expanded_real
#print axioms BerryBuffer.nine_pulls



-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Comparison at the first exceptional crossing with two observed arms.
namespace BerryBuffer
open BerryLow
noncomputable section

lemma shifted_average {z u v w x y : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (mean : z*v+(1-z)*u=z) (uv : u ≤ z) (vz : z ≤ v) (xy : x ≤ y) (xz : x ≤ z) (zw : z ≤ w)
    (loss : x ≤ u ∨ 1 ≤ 2*z ∧ 2*x ≤ y+u) :
    z*max (v-y) 0+(1-z)*max (u-y) 0 ≤ w-x := by
  have lo : 0 ≤ 1-z := by linarith
  rcases le_total y u with le|le
  · rw [max_eq_left (sub_nonneg.mpr le),
      max_eq_left (sub_nonneg.mpr (le.trans (uv.trans vz)))]
    linarith only [mean,zw,xy]
  rw [max_eq_right (sub_nonpos.mpr le),mul_zero,add_zero]
  have wx : x ≤ w := xz.trans zw
  rcases le_total v y with l|l
  · rw [max_eq_right (sub_nonpos.mpr l),mul_zero]
    exact sub_nonneg.mpr wx
  rw [max_eq_left (sub_nonneg.mpr l)]
  rcases loss with a|a
  · linarith only [mean,zw,mul_le_mul_of_nonneg_left a lo,
      mul_le_mul_of_nonneg_left xy hz]
  linarith only [mean,zw,a.2,mul_nonneg (sub_nonneg.mpr a.1) (sub_nonneg.mpr le)]

lemma three_pulls (X Y : Arm) (o : p X ≤ p Y) (up : p (W X) ≤ p (W Y))
    (loss : p X ≤ p (D (W X)) ∨ 1 ≤ 2*p (W X) ∧ 2*p X ≤ p Y+p (D (W X))) :
    G 2 X Y ≤ 0 := by
  have wx := (p_ltW X).le.trans up
  have down : J 1 (D X) Y = 0 :=
    max_eq_right (OMA.R_finance_berry_two_armed_bandit_R3.lost_one X.a X.b Y.a Y.b
      X.ha X.hb Y.ha Y.hb o)
  have price : p (W Y)-p X ≤ F 1 X (W Y) := by
    apply le_trans _ (show -G 1 X (W Y) ≤ F 1 X (W Y) from le_max_left _ _)
    have high : J 0 (W X) (W Y)=0 := by rw [J,G_zero,max_eq_right (sub_nonpos.mpr up)]
    have low : J 0 (D X) (W Y)=0 := by
      rw [J,G_zero,max_eq_right (sub_nonpos.mpr ((pD_lt X).le.trans wx))]
    rw [G_succ,posAvg,high,low]
    have g (B : Arm) : p B-p X ≤ F 0 X B := by
      rw [F,G_zero,neg_sub];exact le_max_left _ _
    unfold negAvg
    linarith only [p_avg (W Y),mul_le_mul_of_nonneg_left (g (W (W Y))) (p_nonneg (W Y)),
      mul_le_mul_of_nonneg_left (g (D (W Y))) (q_nonneg (W Y))]
  have cost : J 1 (W X) Y ≤ p (W Y)-p X := by
    apply max_le _ (sub_nonneg.mpr wx)
    rw [G_succ]
    have h : 0 ≤ negAvg 0 (W X) Y := add_nonneg
      (mul_nonneg (p_nonneg Y) (F_nonneg _ _ _)) (mul_nonneg (q_nonneg Y) (F_nonneg _ _ _))
    refine (sub_le_self _ h).trans ?_
    unfold posAvg J
    rw [G_zero,G_zero]
    exact shifted_average (p_nonneg _) (p_lt _).le (p_avg _) (pD_lt _).le (p_ltW _).le o (p_ltW _).le up loss
  rw [G_succ,posAvg,down,mul_zero,add_zero]
  exact sub_nonpos.mpr ((mul_le_mul o (cost.trans price) (J_nonneg _ _ _) (p_nonneg _)).trans
    (F_cost 1 X Y))

lemma mixed_low (X : Arm) (x : 2*p X ≤ 1) : p X ≤ p (D (W X)) := by
  rw [pD,sW,le_div_iff₀ (by have := s_pos X; positivity)]
  change p X*(s X+1+1) ≤ X.a+1
  linarith only [ps X,x]

lemma two_five {X Y C B : Arm} {r : ℝ} (o : Assignment X Y r)
    (a : Record Y C 2 1) (b : Record X B 5 3)
    (hi : (1:ℝ) < r*2) (hj : r*5 ≤ 3) : G 2 C B ≤ 0 := by
  have h : p C < r := a.lt o.large (by simpa using hi)
  have g : r ≤ p B := b.ge o.small (by simpa using hj)
  have c : p (W C) ≤ p (W B) :=
    shifted_win o a b (by simpa using hj) (Or.inr ⟨rfl,rfl,rfl,rfl⟩)
  apply three_pulls C B (h.le.trans g) c
  rcases le_total (2*p C) 1 with l|l
  · exact Or.inl (mixed_low C l)
  right
  refine ⟨l.trans (mul_le_mul_of_nonneg_left (p_ltW C).le (by norm_num)),?_⟩
  have e := a.mass
  have w := a.success
  push_cast at e w
  have u : p C*s C = r*s Y + 1 := by rw [ps,w,← o.large,ps]
  have y := s_pos C
  have p0 : 2*p C-r ≤ p (D (W C)) := by
    rw [pD,sW,le_div_iff₀ (by positivity)]
    change (2*p C-r)*(s C+1+1) ≤ C.a+1
    linarith only [u,ps C,h.le,congrArg (fun z => r*z) e]
  linarith only [p0,g]

end
end BerryBuffer
#print axioms BerryBuffer.three_pulls
#print axioms BerryBuffer.two_five

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Four remaining pulls after histories (two draws, one win) and
-- (five draws, three wins). An explicit polynomial with positive coefficients
-- pays for all changes of action in this crossing.
namespace BerryBuffer
open BerryLow
noncomputable section

lemma short_upper (X Y : Arm) (loss : p (D X) ≤ p Y) :
    J 1 X Y ≤ p X*max (p (W X)-p Y) 0 := by
  have h : J 0 (D X) Y=0 := by rw [J,G_zero,max_eq_right (sub_nonpos.mpr loss)]
  have u : 0 ≤ negAvg 0 X Y := add_nonneg
    (mul_nonneg (p_nonneg _) (F_nonneg _ _ _))
    (mul_nonneg (q_nonneg _) (F_nonneg _ _ _))
  apply max_le _ (mul_nonneg (p_nonneg _) (le_max_right _ _))
  rw [G_succ,posAvg,h,mul_zero,add_zero,J,G_zero]
  exact sub_le_self _ u

lemma short_lower (X Y : Arm) (mean : p X ≤ p Y) :
    p Y-p X - p X*max (p (W X)-p Y) 0 ≤ F 1 X Y := by
  have f : J 0 (D X) Y=0 := by
    rw [J,G_zero,max_eq_right (sub_nonpos.mpr ((pD_lt X).le.trans mean))]
  have g (B : Arm) : p B-p X ≤ F 0 X B := by rw [F,G_zero,neg_sub];exact le_max_left _ _
  apply le_trans _ (show -G 1 X Y ≤ F 1 X Y from le_max_left _ _)
  rw [G_succ,posAvg,f,mul_zero,add_zero,J,G_zero]
  unfold negAvg
  linarith only [p_avg Y,mul_le_mul_of_nonneg_left (g (W Y)) (p_nonneg Y),
    mul_le_mul_of_nonneg_left (g (D Y)) (q_nonneg Y)]

lemma short_general (X Y : Arm) :
    p Y-p X - p X*(p (W X)-p X) ≤ F 1 X Y := by
  rcases le_total (p X) (p Y) with m|m
  · exact le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (max_le (sub_le_sub le_rfl m) (sub_nonneg.mpr (p_ltW X).le)) (p_nonneg X)))
      (short_lower X Y m)
  exact le_trans (sub_nonpos.mpr ((sub_nonpos.mpr m).trans
    (mul_nonneg (p_nonneg X) (sub_nonneg.mpr (p_ltW X).le)))) (F_nonneg _ _ _)

lemma one_spread (X Y : Arm) (o : p X ≤ p Y) (d : p (D X) ≤ p Y) :
    G 1 X Y ≤ p X * max (p (W X)-p Y) 0 - p Y*(p (W Y)-p X) := by
  have f : J 0 (D X) Y=0 := by rw [J,G_zero,max_eq_right (sub_nonpos.mpr d)]
  rw [G_succ,posAvg,f,mul_zero,add_zero,J,G_zero]
  have e := F_cost 0 X Y
  rw [F,G_zero,neg_sub,max_eq_left (sub_nonneg.mpr (o.trans (p_ltW Y).le))] at e
  exact sub_le_sub le_rfl e

lemma four_raw (X Y : Arm) (o : p X ≤ p Y)
    (w : p (W X) ≤ p (W Y)) (d : p (D (W X)) ≤ p X)
    (dd : p (W (D (W X))) ≤ p Y) :
    G 2 (W X) Y + G 2 X (W Y) ≤
      p (W X)*p (W (W X))*max (p (W (W (W X)))-p Y) 0 -
      (p (W Y)-p X) + (1-p (W Y))*p X*(p (W X)-p X) +
      p X*p (W X)*max (p (W (W X))-p (W Y)) 0 -
      p X*p (W Y)*(p (W (W Y))-p (W X)) := by
  have f : J 1 (D (W X)) Y=0 := by
    have b := short_upper (D (W X)) Y ((pD_lt _).le.trans (d.trans o))
    rw [max_eq_right (sub_nonpos.mpr dd),mul_zero] at b
    exact le_antisymm b (J_nonneg _ _ _)
  have e : J 1 (D X) (W Y) = 0 :=
    max_eq_right (OMA.R_finance_berry_two_armed_bandit_R3.lost_one X.a X.b (W Y).a
      (W Y).b X.ha X.hb (W Y).ha (W Y).hb (o.trans (p_ltW Y).le))
  have u := short_upper (W (W X)) Y (show p (D (W (W X))) ≤ p Y from dd)
  have middle := one_spread (W X) (W Y) w (d.trans ((p_ltW X).le.trans w))
  have price := short_lower X (W (W Y)) ((p_ltW X).le.trans (w.trans (p_ltW _).le))
  rw [max_eq_right (sub_nonpos.mpr (w.trans (p_ltW _).le)),mul_zero,sub_zero] at price
  have rem := short_general X (D (W Y))
  have num := mul_le_mul_of_nonneg_right o (F_nonneg 1 (W X) (W Y))
  have identity := congrArg (fun q => p X*q) (F_J 1 (W X) (W Y))
  change G (1+1) (W X) Y + G (1+1) X (W Y) ≤ _
  rw [G_succ,G_succ,posAvg,posAvg,f,e,mul_zero,mul_zero,add_zero,add_zero]
  unfold negAvg
  linarith only [p_avg (W Y),identity,num,
    mul_le_mul_of_nonneg_left middle (p_nonneg X),mul_le_mul_of_nonneg_left u (p_nonneg (W X)),
    mul_le_mul_of_nonneg_left price (p_nonneg (W Y)),mul_le_mul_of_nonneg_left rem (q_nonneg (W Y)),
    mul_nonneg (q_nonneg Y) (F_nonneg 1 (W X) (D Y))]

lemma corridor (t : ℝ) (ht : 0 < t) :
    (3*t+10)/(5*(t+3)) * ((3*t+15)/(5*(t+4))) * (1/(t+5)) +
      (t+4)/(8*(t+6)*(t+3)) +
      (3*t+5)/(5*(t+2))*((3*t+10)/(5*(t+3)))*((t+10)/(5*(t+4)*(t+6))) ≤
    (3*t+10)/(5*(t+2)*(t+6)) + (1/4)*((3*t+5)/(5*(t+7)*(t+3))) := by
  field_simp
  ring_nf
  linarith only [ht,show 0 ≤ t^2 by positivity,show 0 ≤ t^3 by positivity,
    show 0 ≤ t^4 by positivity,show 0 ≤ t^5 by positivity]

lemma scalar_corridor (t r x y z w z₂ z₃ w₂ : ℝ) (ht : 0 < t)
    (hr : 1 ≤ 2*r) (hr1 : r*5 ≤ 3)
    (xx : x=(r*t+1)/(t+2)) (zz : z=(r*t+2)/(t+3))
    (za : z₂=(r*t+3)/(t+4)) (zb : z₃=(r*t+4)/(t+5))
    (ly : (r*t+3)/(t+5) ≤ y) (lw : (r*t+4)/(t+6) ≤ w)
    (lww : (r*t+5)/(t+7) ≤ w₂)
    (xu : x ≤ 1) :
    z*z₂*max (z₃-y) 0-(w-x)+(1-w)*x*(z-x)+x*z*max (z₂-w) 0-x*w*(w₂-z) ≤ 0 := by
  have rp : 0 < r := by linarith
  have x0 : 1/2 ≤ x := by rw [xx,le_div_iff₀ (by positivity)];nlinarith
  have x1 : x ≤ (3*t+5)/(5*(t+2)) := by
    rw [xx];field_simp;linarith only [mul_le_mul_of_nonneg_right hr1 ht.le]
  have w0 : (t+8)/(2*(t+6)) ≤ w := by
    apply le_trans _ lw; field_simp;linarith only [mul_le_mul_of_nonneg_right hr ht.le]
  have w1 : 1/2 ≤ w := le_trans (by rw [le_div_iff₀ (by positivity)];linarith) w0
  have z1 : z ≤ (3*t+10)/(5*(t+3)) := by
    rw [zz];field_simp;linarith only [mul_le_mul_of_nonneg_right hr1 ht.le]
  have z2 : z₂ ≤ (3*t+15)/(5*(t+4)) := by
    rw [za];field_simp;linarith only [mul_le_mul_of_nonneg_right hr1 ht.le]
  have z3 : max (z₃-y) 0 ≤ 1/(t+5) := by
    apply max_le _ (by positivity)
    rw [zb];linarith only [ly,show (r*t+4)/(t+5)=(r*t+3)/(t+5)+1/(t+5) by ring]
  have zw : max (z₂-w) 0 ≤ (t+10)/(5*(t+4)*(t+6)) := by
    apply max_le _ (by positivity)
    rw [za]
    apply le_trans (sub_le_sub le_rfl lw)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hr1 ht.le]
  have wz : (3*t+5)/(5*(t+7)*(t+3)) ≤ w₂-z := by
    rw [zz]
    apply le_trans _ (sub_le_sub lww le_rfl)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hr1 ht.le]
  have wx : (3*t+10)/(5*(t+2)*(t+6)) ≤ w-x := by
    rw [xx]
    apply le_trans _ (sub_le_sub lw le_rfl)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hr1 ht.le]
  have mid : (1-w)*x*(z-x) ≤ (t+4)/(8*(t+6)*(t+3)) := by
    have e : z-x=(1-x)/(t+3) := by rw [xx,zz];field_simp;ring
    rw [e,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have l : 1-w ≤ (t+4)/(2*(t+6)) := by
      linarith only [w0,show (t+4)/(2*(t+6)) + (t+8)/(2*(t+6))=1 by field_simp;ring]
    have m := mul_le_mul l (show x*(1-x) ≤ 1/4 by nlinarith [sq_nonneg (2*x-1)])
      (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have j : (t+4)/(8*(t+6)*(t+3))*(t+3)=(t+4)/(2*(t+6))*(1/4) := by field_simp;ring
    linarith only [m,j]
  have z0 : 0 < z := by rw [zz];positivity
  have z0' : 0 < z₂ := by rw [za];positivity
  have xp : 0 < x := by linarith
  have wp : 0 < w := by linarith
  have a := mul_le_mul (mul_le_mul z1 z2 z0'.le (by positivity)) z3
    (le_max_right _ _) (by positivity)
  have b := mul_le_mul (mul_le_mul x1 z1 z0.le (by positivity)) zw
    (le_max_right _ _) (by positivity)
  have low : 1/4 ≤ x*w := by
    nlinarith only [x0,w1,mul_nonneg (sub_nonneg.mpr x0) (sub_nonneg.mpr w1)]
  have c := mul_le_mul low wz (by positivity) (by positivity)
  linarith only [a,b,c,mid,wx,corridor t ht]

end
end BerryBuffer
#print axioms BerryBuffer.four_raw
#print axioms BerryBuffer.scalar_corridor


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow
noncomputable section

lemma ray_ratio {s t r a b : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hb : 0 < b) (hw : r*b ≤ a) :
    (r*t+a)/(t+b) ≤ (r*s+a)/(s+b) := by
  have ht := hs.trans_le hst
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hw)]

lemma two_five_long {X Y C B : Arm} {r : ℝ} (o : Assignment X Y r)
    (a : Record Y C 2 1) (b : Record X B 5 3)
    (hi : (1:ℝ) < r*2) (hj : r*5 ≤ 3) : G 3 C B ≤ 0 := by
  have h : p C < r := a.lt o.large (by simpa using hi)
  have g : r ≤ p B := b.ge o.small (by simpa using hj)
  have mean := h.le.trans g
  have up : p (W C) ≤ p (W B) :=
    shifted_win o a b (by simpa using hj) (Or.inr ⟨rfl,rfl,rfl,rfl⟩)
  have ca := a.success
  have cb := b.success
  have ma := a.mass
  have mb := b.mass
  push_cast at ca cb ma mb
  rw [← ps Y,o.large] at ca
  rw [← ps X,o.small] at cb
  have xeq : p C=(r*s Y+1)/(s Y+2) := by rw [p,ca,ma]
  have zeq : p (W C)=(r*s Y+2)/(s Y+3) := by rw [pW,ca,ma];ring
  have zee : p (W (W C))=(r*s Y+3)/(s Y+4) := by
    rw [pW,sW,ma]
    change (C.a+1+1)/(s Y+2+1+1)=_
    rw [ca];ring
  have zzz : p (W (W (W C)))=(r*s Y+4)/(s Y+5) := by
    rw [pW,sW,sW,ma]
    change (C.a+1+1+1)/(s Y+2+1+1+1)=_
    rw [ca];ring
  have yeq : p B=(r*s X+3)/(s X+5) := by rw [p,cb,mb]
  have weq : p (W B)=(r*s X+4)/(s X+6) := by rw [pW,cb,mb];ring
  have wee : p (W (W B))=(r*s X+5)/(s X+7) := by
    rw [pW,sW,mb]
    change (B.a+1+1)/(s X+5+1+1)=_
    rw [cb];ring
  have low : (r*s Y+3)/(s Y+5) ≤ p B :=
    (ray_ratio (s_pos X) o.order (by norm_num : (0:ℝ)<5) hj).trans_eq yeq.symm
  have lowu : (r*s Y+4)/(s Y+6) ≤ p (W B) :=
    (ray_ratio (s_pos X) o.order (by norm_num : (0:ℝ)<6) (by linarith : r*6 ≤ 4)).trans_eq weq.symm
  have lowv : (r*s Y+5)/(s Y+7) ≤ p (W (W B)) :=
    (ray_ratio (s_pos X) o.order (by norm_num : (0:ℝ)<7) (by linarith : r*7 ≤ 5)).trans_eq wee.symm
  have mix : p (D (W C)) ≤ p C := by
    have ys := s_pos Y
    have u : 1 ≤ 2*p C := by rw [xeq];field_simp;linarith only [mul_lt_mul_of_pos_right hi ys]
    rw [pD,sW,div_le_iff₀ (by have := s_pos C; positivity)]
    change C.a+1 ≤ p C*(s C+1+1)
    linarith only [ps C,u]
  have one : p (W (D (W C))) ≤ p B := by
    have key : p (W (D (W C))) = (r*s Y+3)/(s Y+5) := by
      rw [pW,sD,sW,ma]
      change (C.a+1+1)/(s Y+2+1+1+1)=_
      rw [ca];ring
    exact key.le.trans low
  have bound := (four_raw C B mean up mix one).trans (scalar_corridor _ _ _ _ _ _ _ _ _
    (s_pos Y) (by linarith only [hi]) hj xeq zeq zee zzz low lowu lowv (p_lt C).le)
  have gone : J 2 (D C) B=0 := by
    have u : p (D C) ≤ p B := (pD_lt C).le.trans mean
    have v : p (W (D C)) ≤ p (W B) := mix.trans (mean.trans (p_ltW _).le)
    have w : 2*p (D C) ≤ p B+p (D (W (D C))) := by
      have z : p (D C)-p (D (W (D C))) ≤ p C-p (D C) := by
        calc
          _ ≤ p (D C)-p (D (D C)) := sub_le_sub le_rfl (p_ltW (D (D C))).le
          _ = p (D C)/(s C+1+1) := by rw [moveD,sD]
          _ ≤ p C/(s C+1) := (div_le_div_of_nonneg_right (pD_lt C).le
            (add_pos (add_pos (s_pos C) one_pos) one_pos).le).trans
            (div_le_div_of_nonneg_left (p_nonneg C) (add_pos (s_pos C) one_pos)
              (le_add_of_nonneg_right zero_le_one))
          _ = p C-p (D C) := (moveD C).symm
      linarith only [z,mean]
    apply max_eq_right
    apply three_pulls _ _ u v
    rcases le_total (2*p (D C)) 1 with l|l
    · exact Or.inl (mixed_low _ l)
    exact Or.inr ⟨l.trans (mul_le_mul_of_nonneg_left (p_ltW _).le (by norm_num)),w⟩
  have q : J 2 (W C) B ≤ F 2 C (W B) := by
    apply max_le _ (F_nonneg _ _ _)
    exact le_trans (by linarith only [bound] : G 2 (W C) B ≤ -G 2 C (W B)) (le_max_left _ _)
  rw [G_succ,posAvg,gone,mul_zero,add_zero]
  exact sub_nonpos.mpr ((mul_le_mul mean q (J_nonneg _ _ _) (p_nonneg _)).trans (F_cost 2 C B))

end
end BerryBuffer
#print axioms BerryBuffer.two_five_long

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow
noncomputable section

variable {X Y C B : Arm} {i j k l h n : ℕ} {r : ℝ}

lemma secant_hit (C B : Arm) (o : p C ≤ p B)
    (u : p (W C) + p C ≤ p (W B) + p B) : G 1 C B ≤ 0 := by
  have d : J 0 (D C) B = 0 := by
    rw [J,G_zero,max_eq_right (sub_nonpos.mpr ((pD_lt C).le.trans o))]
  have up : J 0 (W C) B ≤ F 0 C (W B) := by
    rw [J,F,G_zero,G_zero,neg_sub]
    exact max_le_max_right _ (by linarith only [u])
  have cost := mul_le_mul o up (J_nonneg 0 (W C) B) (p_nonneg _)
  rw [G_succ,posAvg,d,mul_zero,add_zero]
  exact sub_nonpos.mpr (cost.trans (F_cost 0 C B))

lemma two_seven (o : Assignment X Y r) (a : Record Y C 2 1) (b : Record X B 7 4)
    (hi : (1:ℝ) < r*2) (hj : r*7 ≤ 4) : G 1 C B ≤ 0 := by
  have x := a.lt o.large (by simpa using hi)
  have y := b.ge o.small (by simpa using hj)
  apply secant_hit C B (x.le.trans y)
  have ca := a.success
  have cb := b.success
  have ma := a.mass
  have mb := b.mass
  push_cast at ca cb ma mb
  rw [← ps Y,o.large] at ca
  rw [← ps X,o.small] at cb
  have t := s_pos Y
  have ex : p C = r-(2*r-1)/(s Y+2) := by
    rw [p,ca,ma]; field_simp;ring
  have ez : p (W C) = r+(2-3*r)/(s Y+3) := by
    rw [pW,ca,ma]
    rw [show r*s Y+1+1=r*s Y+2 by ring,show s Y+2+1=s Y+3 by ring]
    field_simp;ring
  have m : (2*r-1)/(s Y+3) ≤ (2*r-1)/(s Y+2) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have u : p (W C)+p C ≤ 2*r+(3-5*r)/(s Y+3) := by
    rw [ex,ez]
    have e : (2-3*r)/(s Y+3)-(2*r-1)/(s Y+3)=(3-5*r)/(s Y+3) := by ring
    linarith only [m,e]
  have ly : r+(4-7*r)/(s Y+7) ≤ p B := by
    rw [p,cb,mb]
    refine le_trans ?_ (ray_ratio (s_pos X) o.order (by norm_num : (0:ℝ)<7) hj)
    field_simp; exact le_of_eq (by ring)
  have lw : r+(5-8*r)/(s Y+8) ≤ p (W B) := by
    rw [pW,cb,mb,show r*s X+4+1=r*s X+5 by ring,show s X+7+1=s X+8 by ring]
    refine le_trans ?_ (ray_ratio (s_pos X) o.order (by norm_num : (0:ℝ)<8) (by linarith))
    field_simp;exact le_of_eq (by ring)
  have c : (4-7*r)/(s Y+8) ≤ (4-7*r)/(s Y+7) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have d : (3-5*r)/(s Y+3) ≤ (5-8*r)/(s Y+8)+(4-7*r)/(s Y+8) := by
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ 3-5*r by linarith) (show 0 ≤ 2*s Y+1 by positivity)]
  linarith only [u,c,d,ly,lw]

lemma two_six (o : Assignment X Y r) (a : Record Y C 2 1)
    (b : Record X B 6 4) (hj : r*6 ≤ 4) : p (W C) ≤ p (W B) := by
  have ca := a.success
  have cb := b.success
  have ma := a.mass
  have mb := b.mass
  push_cast at ca cb ma mb
  rw [← ps Y,o.large] at ca
  rw [← ps X,o.small] at cb
  rw [pW,pW,ca,cb,ma,mb,div_le_div_iff₀
    (by have := s_pos Y;positivity) (by have := s_pos X;positivity)]
  have boost := mul_le_mul_of_nonneg_left o.order
    (show 0 ≤ 5-7*r by linarith)
  have n := mul_nonneg (show 0 ≤ 3-4*r by linarith) (s_pos X).le
  linarith only [boost,n]

lemma two_seven_more (o : Assignment X Y r) (a : Record Y C 2 1)
    (b : Record X B 7 5) (hj : r*7 ≤ 5) : p (W C) ≤ p (W B) := by
  have ca := a.success
  have cb := b.success
  have ma := a.mass
  have mb := b.mass
  push_cast at ca cb ma mb
  rw [← ps Y,o.large] at ca
  rw [← ps X,o.small] at cb
  rw [pW,pW,ca,cb,ma,mb,div_le_div_iff₀
    (by have := s_pos Y;positivity) (by have := s_pos X;positivity)]
  have boost := mul_le_mul_of_nonneg_left o.order
    (show 0 ≤ 6-8*r by linarith)
  have n := mul_nonneg (show 0 ≤ 4-5*r by linarith) (s_pos X).le
  linarith only [boost,n]

lemma three_five (o : Assignment X Y r) (a : Record Y C 3 1)
    (b : Record X B 5 2) (hi : (1:ℝ) < r*3) (hj : r*5 ≤ 2) :
    G 2 C B ≤ 0 := by
  have x := a.lt o.large (by simpa using hi)
  have y := b.ge o.small (by simpa using hj)
  exact three_pulls _ _ (x.le.trans y)
    (shifted_win o a b (by simpa using hj) (Or.inl ⟨rfl,rfl,by decide⟩))
    (Or.inl (mixed_low C (by linarith only [x,hj])))

lemma exceptional_two (o : Assignment X Y r) (a : Record Y C 2 1)
    (hi : (1:ℝ) < r*2) (g : r ≤ p B) (w : p (W C) ≤ p (W B)) : G 2 C B ≤ 0 := by
  have x := a.lt o.large (by simpa using hi)
  apply three_pulls C B (x.le.trans g) w
  rcases le_total (2*p C) 1 with l|l
  · exact Or.inl (mixed_low C l)
  right
  refine ⟨l.trans (mul_le_mul_of_nonneg_left (p_ltW C).le (by norm_num)),?_⟩
  have e := a.mass
  have v := a.success
  push_cast at e v
  have u : p C*s C = r*s Y + 1 := by rw [ps,v,← o.large,ps]
  have y := s_pos C
  have p0 : 2*p C-r ≤ p (D (W C)) := by
    rw [pD,sW,le_div_iff₀ (by positivity)]
    change (2*p C-r)*(s C+1+1) ≤ C.a+1
    linarith only [u,ps C,x.le,congrArg (fun z => r*z) e]
  linarith only [p0,g]

lemma three_six (o : Assignment X Y r) (a : Record Y C 3 1)
    (b : Record X B 6 3) (hj : r*6 ≤ 3) : p (W C) ≤ p (W B) := by
  have ca := a.success
  have cb := b.success
  have ma := a.mass
  have mb := b.mass
  push_cast at ca cb ma mb
  rw [← ps Y,o.large] at ca
  rw [← ps X,o.small] at cb
  rw [pW,pW,ca,cb,ma,mb,div_le_div_iff₀
    (by have := s_pos Y;positivity) (by have := s_pos X;positivity)]
  have boost := mul_le_mul_of_nonneg_left o.order
    (show 0 ≤ 4-7*r by linarith)
  have e := mul_nonneg (show 0 ≤ 2-3*r by linarith) (s_pos X).le
  linarith only [boost,e]

set_option maxHeartbeats 1200000 in
lemma limit_cases (ij : i < j) (hk : 0 < k) (ki : k < i)
    (len : h+i+j ≤ 10) (hh : 0 < h) (more : i-k < j-l) (det : k*j < l*i) :
    (i=2 ∧ k=1 ∧ j=5 ∧ l=3 ∧ h≤3) ∨
    (i=2 ∧ k=1 ∧ j=6 ∧ l=4 ∧ h≤2) ∨
    (i=2 ∧ k=1 ∧ j=7 ∧ l=4 ∧ h=1) ∨
    (i=2 ∧ k=1 ∧ j=7 ∧ l=5 ∧ h=1) ∨
    (i=3 ∧ k=1 ∧ j=5 ∧ l=2 ∧ h≤2) ∨
    (i=3 ∧ k=1 ∧ j=6 ∧ l=3 ∧ h=1) := by
  have lk : k < l := by
    by_contra! h
    exact det.not_ge (Nat.mul_le_mul h ij.le)
  have ij2 : i+2 ≤ j := by omega
  have e : i=2 ∨ i=3 := by omega
  rcases e with rfl|rfl
  · have e : k=1 := by omega
    subst k
    rw [one_mul] at det
    rcases (show j=5 ∨ j=6 ∨ j=7 by omega) with rfl|rfl|rfl
    · exact Or.inl ⟨rfl,rfl,rfl,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,by omega,by omega⟩)
    rcases (show l=4 ∨ l=5 by omega) with rfl|rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,by omega⟩))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,by omega⟩)))
  have e : k=1 ∨ k=2 := by omega
  rcases e with rfl|rfl
  · right;right;right;right
    rcases (show j=5 ∨ j=6 by omega) with rfl|rfl
    · exact Or.inl ⟨rfl,rfl,rfl,by omega,by omega⟩
    exact Or.inr ⟨rfl,rfl,rfl,by omega,by omega⟩
  exfalso
  omega

lemma small_cross {n : ℕ} (o : Assignment X Y r) (a : Record Y C i k)
    (b : Record X B j l) (hi : (k:ℝ) < r*i) (hj : r*j ≤ l)
    (time : h+i+j ≤ n) (small : n ≤ 10)
    (early : ∀ m<n, ∀ A B : Arm, s A ≤ s B → p B ≤ p A → 0 ≤ G m A B) :
    G h C B ≤ 0 := by
  have mean := (a.lt o.large hi).le.trans (b.ge o.small hj)
  have ik := a.limit
  have hk := a.count
  have jl := b.limit
  rcases le_or_gt (s B) (s C) with mass|mass
  · rw [G_swap]
    exact neg_nonpos.mpr (early h (by omega) B C mass mean)
  have ij : i<j := by
    rw [a.mass,b.mass] at mass
    exact_mod_cast (show (i:ℝ) < j by linarith only [mass,o.order])
  rcases Nat.eq_zero_or_pos h with rfl|pos
  · rw [G_zero];exact sub_nonpos.mpr mean
  rcases le_or_gt (j-l) (i-k) with count|count
  · have w : C.a ≤ B.a := by
      rw [← ps C,← ps B]
      exact mul_le_mul mean mass.le (s_pos C).le (p_nonneg B)
    apply G_bad _ w
    have ca : C.b = (1-r)*s Y+((i:ℝ)-k) := by
      have one : Y.a=r*s Y := by rw [← o.large,ps]
      have e := a.mass
      change C.a+C.b = s Y+i at e
      linarith only [one,e,a.success]
    have cb : B.b = (1-r)*s X+((j:ℝ)-l) := by
      have one : X.a=r*s X := by rw [← o.small,ps]
      have e := b.mass
      change B.a+B.b = s X+j at e
      linarith only [one,e,b.success]
    rw [ca,cb]
    exact add_le_add (mul_le_mul_of_nonneg_left o.order (sub_nonneg.mpr o.lt.le))
      (by simpa only [Nat.cast_sub a.limit,Nat.cast_sub b.limit] using
        (show ((j-l:ℕ):ℝ) ≤ ((i-k:ℕ):ℝ) by exact_mod_cast count))
  have ki : k < i := by
    exact_mod_cast (hi.trans_le (show r*(i:ℝ) ≤ i by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right o.lt.le (Nat.cast_nonneg (α:=ℝ) i)))
  have det : k*j < l*i := by
    have j0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have v : (k:ℝ)*j < l*(i:ℝ) := by
      linarith only [mul_lt_mul_of_pos_right hi j0,mul_le_mul_of_nonneg_right hj
        (Nat.cast_nonneg (α:=ℝ) i)]
    exact_mod_cast v
  have g := b.ge o.small hj
  rcases limit_cases ij hk ki (time.trans small) pos count det with
    ⟨rfl,rfl,rfl,rfl,rem⟩|⟨rfl,rfl,rfl,rfl,rem⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rem⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · have w := shifted_win o a b hj (Or.inr ⟨rfl,rfl,rfl,rfl⟩)
    rcases show h=1 ∨ h=2 ∨ h=3 by omega with rfl|rfl|rfl
    · exact two_pulls _ _ mean w
    · exact exceptional_two o a (by simpa using hi) g w
    exact two_five_long o a b (by simpa using hi) (by simpa using hj)
  · have w := two_six o a b (by simpa using hj)
    rcases show h=1 ∨ h=2 by omega with rfl|rfl
    · exact two_pulls _ _ mean w
    exact exceptional_two o a (by simpa using hi) g w
  · exact two_seven o a b (by simpa using hi) (by simpa using hj)
  · exact two_pulls _ _ mean (two_seven_more o a b (by simpa using hj))
  · rcases show h=1 ∨ h=2 by omega with rfl|rfl
    · exact two_pulls _ _ mean (shifted_win o a b hj (Or.inl ⟨rfl,rfl,by decide⟩))
    exact three_five o a b (by simpa using hi) (by simpa using hj)
  exact two_pulls _ _ mean (three_six o a b (by simpa using hj))

end
end BerryBuffer
#print axioms BerryBuffer.limit_cases
#print axioms BerryBuffer.small_cross


-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le finite_range)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

variable {X Y A B C Z : Arm} {i j k l n h : ℕ} {r : ℝ}

def VerifiedEarlier (n : ℕ) : Prop :=
  n ≤ 10 ∧ ∀ m<n, ∀ A B : Arm, s A ≤ s B → p B ≤ p A → 0 ≤ G m A B

lemma finite_branch (o : Assignment X Y r) (range : VerifiedEarlier n)
    (ih : Legs n h X Y r)
    (a : Record X A i k) (c : Record Y C i k)
    (b : Record X B j l) (z : Record Y Z j l) (hi : r*i ≤ k) (hj : r*j ≤ l)
    (time : h+1+i+j ≤ n) :
    posAvg h C B ≤ posAvg h A Z := by
  have u : J h (W C) B ≤ J h (W A) Z :=
    max_le_max_right _ (ih _ _ _ _ _ _ _ _ a.up c.up b z
      (by push_cast;linarith only [hi,o.lt]) hj (by omega))
  have d : J h (D C) B ≤ J h (D A) Z := by
    rcases le_or_gt (r*((i+1:ℕ):ℝ)) (k:ℝ) with stay|drop
    · exact max_le_max_right _ (ih _ _ _ _ _ _ _ _ a.down c.down b z stay hj (by omega))
    have zero := small_cross o c.down b drop hj (show h+(i+1)+j ≤ n by omega) range.1 range.2
    exact max_le (zero.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
  exact avg_le (p_nonneg C) (p_lt C).le (Record.lead_order o a c hi) u d (J_order _ _ _)

theorem finite_matched (o : Assignment X Y r) (range : VerifiedEarlier n) (h : ℕ) : Legs n h X Y r := by
  induction h with
  | zero =>
    intro A C B Z i k j l a c b z hi hj _
    rw [G_zero,G_zero]
    exact sub_le_sub (Record.lead_order o a c hi) (Record.lead_order o b z hj)
  | succ h ih =>
    intro A C B Z i k j l a c b z hi hj time
    have left := finite_branch o range ih a c b z hi hj time
    have right := finite_branch o range ih b z a c hj hi (by omega)
    rw [G_succ,G_succ,← gain_exchange,← gain_exchange]
    exact sub_le_sub left right

lemma finite_drop (o : Assignment X Y r) (range : VerifiedEarlier n) (c : Record Y C i k)
    (drop : (k:ℝ)<r*i) (time : h+i ≤ n) : G h C X ≤ 0 := by
  have m : s X ≤ s C := by rw [c.mass];linarith only [o.order,Nat.cast_nonneg (α:=ℝ) i]
  have ik := c.limit
  have k1 := c.count
  rw [G_swap]
  exact neg_nonpos.mpr (range.2 h (by omega) X C m ((c.lt o.large drop).le.trans_eq o.small.symm))

theorem finite_axis (o : Assignment X Y r) (range : VerifiedEarlier n) (safe : Enough n X Y r)
    (a : Record X A i k) (c : Record Y C i k) (hi : r*i ≤ k) (time : h+i ≤ n) :
    J h C X ≤ J h A Y := by
  induction h generalizing A C i k with
  | zero =>
    unfold J
    rw [G_zero,G_zero,o.small,o.large]
    exact max_le_max_right _ (sub_le_sub (Record.lead_order o a c hi) le_rfl)
  | succ h ih =>
    have u := ih a.up c.up (by push_cast;linarith only [hi,o.lt]) (by omega)
    have d : J h (D C) X ≤ J h (D A) Y := by
      rcases le_or_gt (r*((i+1:ℕ):ℝ)) (k:ℝ) with stay|drop
      · exact ih a.down c.down stay (by omega)
      have v := finite_drop o range c.down drop (show h+(i+1)≤n by omega)
      exact max_le (v.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h A Y :=
      avg_le (p_nonneg C) (p_lt C).le (Record.lead_order o a c hi) u d (J_order h A Y)
    have both := finite_matched o range h _ _ _ _ _ _ _ _ a c (Record.first X) (Record.first Y)
      hi (by simpa using o.lt.le) (by omega)
    have neg : p Y * F h A (W Y) ≤ negAvg h C X := by
      rw [o.large,← o.small]
      exact (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg both))
        (p_nonneg X)).trans (F_cost h C X)
    rcases le_or_gt (G h (D Y) A) 0 with nonpos|strict
    · have f : F h A (D Y) = 0 := by rw [F_swap,J,max_eq_right nonpos]
      have cost : negAvg h A Y ≤ negAvg h C X := by
        rw [negAvg,f,mul_zero,add_zero]
        exact neg
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos cost
    have cost := safe h A i k a hi time strict
    rw [← F_swap h A (W Y),← gain_exchange] at cost
    have gone : G (h+1) C X ≤ 0 := by rw [G_succ];exact sub_nonpos.mpr (pos.trans (cost.trans neg))
    exact max_le (gone.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

theorem finite_prior (o : Assignment X Y r) (range : VerifiedEarlier n) (safe : Enough n X Y r) :
    0 ≤ G n X Y := by
  suffices all : ∀ h : ℕ, h ≤ n → 0 ≤ G h X Y from all n le_rfl
  intro h
  induction h with
  | zero => intro _; rw [G_zero,o.small,o.large,sub_self]
  | succ h ih =>
    intro le
    have v : 0 ≤ G h X (D Y) := (ih (by omega)).trans
      (G_anti h X (B:=D Y) (C:=Y) le_rfl (le_add_of_nonneg_right zero_le_one))
    have a := finite_axis o range safe (Record.first X) (Record.first Y) (by simpa using o.lt.le) le
    rw [G_succ,posAvg,negAvg,F_eq h v,mul_zero,add_zero,F_swap,o.small,o.large]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a o.pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o.lt.le) (J_nonneg _ _ _))))

theorem ten_index (n : ℕ) (hn : n ≤ 10) (X Y : Arm)
    (ord : s X ≤ s Y) (mean : p Y ≤ p X) : 0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    have early : VerifiedEarlier n := ⟨hn,fun m e A B => ih m e (by omega) A B⟩
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply finite_prior o early
    intro m B i k b good time pos
    have cmp := b.ge me good
    have mass : s (D Y) < s B := by
      by_contra! le
      have g := early.2 m (by omega) B (D Y) le ((pD_lt Y).le.trans cmp)
      rw [G_swap] at g
      exact pos.not_ge (neg_nonneg.mp g)
    by_contra! bad
    have late := late_only cmp pos bad
    have sb : s Y ≤ s B := by rw [sD] at mass; linarith
    have inc : Y.a < B.a := by
      rw [← ps Y,← ps B]
      have lp : s Y < s B := by rw [sD] at mass; linarith
      exact (mul_lt_mul_of_pos_left lp (p_pos Y)).trans_le
        (mul_le_mul_of_nonneg_right cmp (s_pos B).le)
    have v : Y.b+1 < B.b :=
      lt_of_not_ge (fun h => pos.not_ge (G_bad m (A:=D Y) (B:=B) inc.le h))
    have prior : U.b ≤ Y.b := by
      have t := mul_le_mul_of_nonneg_left o.order (q_nonneg Y)
      have a : p Y*s U=U.a := by rw [← o.small,ps]
      have y := ps Y
      unfold s at t a y
      linarith only [t,a,y]
    have two : k+2 ≤ i := by
      have t : (k:ℝ)+1 < i := by linarith only [prior,v,record_loss b]
      have h : k+1 < i := by exact_mod_cast t
      omega
    have big := (necessity o b good time sb pos bad).1
    have lo := long_only o b good time big inc v two late
    have h10 : (n:ℝ) ≤ 10 := by exact_mod_cast hn
    linarith only [big,lo,h10]

theorem eleven_pulls (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (hn : n ≤ 10) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  sub_nonneg.mp (ten_index n hn ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he)

end
end BerryBuffer
#print axioms BerryBuffer.finite_matched
#print axioms BerryBuffer.finite_prior
#print axioms BerryBuffer.ten_index
#print axioms BerryBuffer.eleven_pulls


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The earlier matched-observation bound from Witness.lean.
namespace BerryWidth
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (swap_gap equal_actions exchange monotone_gap avg_le)
lemma opposed (n : ℕ) (a b u v c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (hd : 0 < d) (hs : u+v ≤ a+b)
    (h : b * (u+v+n) ≤ v * (a+b+n)) :
    pullFirst n u v c d - pullSecond n u v c d ≤
      pullFirst n a b c d - pullSecond n a b c d := by
  induction n generalizing a b u v c d with
  | zero =>
    simp only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one]
    refine sub_le_sub ?_ le_rfl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [Nat.cast_zero, add_zero] at h
    linarith
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have hmean : u/(u+v) ≤ a/(a+b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rcases le_total v b with h' | h'
      · nlinarith only [h,mul_le_mul_of_nonneg_right h' (show 0 ≤ (n:ℝ)+1 by positivity)]
      · nlinarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ u+v by positivity),
          mul_le_mul_of_nonneg_left hs hv.le]
    have hdil : b*(u+v+(n:ℝ)) ≤ v*(a+b+(n:ℝ)) := by
      rcases le_total v b with h' | h'
      · linarith
      exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hv.le)
    rw [exchange n _ _ _ _ (by positivity) (by positivity),
        exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · rw [show b/(a+b) = 1-a/(a+b) by field_simp; ring,
          show v/(u+v) = 1-u/(u+v) by field_simp; ring]
      apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hmean
      · exact max_le_max_right _ (ih _ _ _ _ _ _ (by positivity) hb (by positivity) hv hc hd
          (by linarith) (by linarith))
      · exact max_le_max_right _ (ih _ _ _ _ _ _ ha (by positivity) hu (by positivity) hc hd
          (by linarith) (by linarith))
      · apply max_le_max_right
        exact monotone_gap _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg
          (ih a b u v (c+1) d ha hb hu hv (by positivity) hd hs hdil))) (by positivity))
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg
          (ih a b u v c (d+1) ha hb hu hv hc (by positivity) hs hdil))) (by positivity))

lemma reach (m : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a+b ≤ c+d) (w : 0 < gap m a b c d) : b*(c+d+m) < d*(a+b+m) := by
  by_contra! h
  have hh := opposed m c d a b c d hc hd ha hb hc hd ht h
  rw [equal_actions m c d, sub_self] at hh
  exact w.not_ge hh

end BerryWidth
#print axioms BerryWidth.reach

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow BerryWidth
noncomputable section

lemma three_counts {x y a b u v m : ℝ} (x1 : 1 < x) (x2 : 2*x ≤ y)
    (p : a*y=x*b) (off : a ≤ x) (hit : u=a+1) (prior : 2*a ≤ b)
    (miss : v=b+2) (md : y+1 < v)
    (time : m ≤ 7) (reach : u*(y+1)-x*v < m*(v-y-1))
    (late : u+v+2+extra u v < y+m) (width : 2 < (x-1)*(y+m-1)) : False := by
  have t : extra u v=u := min_eq_left ((show u ≤ v-u by linarith only [prior,hit,miss]).trans
    (le_max_left _ _))
  have gap : 2*(x-a) ≤ y-b := by
    apply le_of_mul_le_mul_left _ (by linarith only [x1] : 0 < x)
    linarith only [p,mul_le_mul_of_nonneg_right x2 (sub_nonneg.mpr off)]
  have live : u+(y-2*x) < 7*(1-(y-b)) := by
    linarith only [reach,mul_le_mul_of_nonneg_right time (show 0 ≤ v-y-1 by linarith only [md]),
      p,congrArg (fun z => x*z) miss,congrArg (fun z => y*z) hit,miss,hit]
  have c : 30*x+4*(y-2*x) < 37 := by linarith only [live,gap,late,miss,hit,t,time]
  have ub : x ≤ 37/30 := by linarith only [c,x2]
  have cap : (x-1)*(61-22*x) ≤ 8 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ub) (show 0 ≤ 83-22*(x+37/30) by linarith only [ub])]
  linarith only [cap,width,mul_le_mul_of_nonneg_left
    (show 4*(y+m-1) ≤ 61-22*x by linarith only [time,c]) (sub_nonneg.mpr x1.le)]

lemma four_one {x y a b u v m : ℝ} (x1 : 1 < x) (x3 : 3*x ≤ y)
    (p : a*y=x*b) (off : a ≤ x) (hit : u=a+1) (prior : 3*a ≤ b)
    (miss : v=b+3) (md : y+1 < v) (time : m ≤ 6)
    (late : u+v+2+extra u v < y+m) (width : 2 < (x-1)*(y+m-1)) : False := by
  have t : extra u v=u := min_eq_left ((show u ≤ v-u by linarith only [prior,hit,miss,x1,x3,md]).trans
    (le_max_left _ _))
  have gap : 3*(x-a) ≤ y-b := by
    apply le_of_mul_le_mul_left _ (by linarith only [x1] : 0 < x)
    linarith only [p,mul_le_mul_of_nonneg_right x3 (sub_nonneg.mpr off)]
  have u1 : u < 3/2 := by linarith only [late,t,md,time]
  have x7 : x ≤ 7/6 := by linarith only [gap,u1,md,miss,hit]
  have y4 : y ≤ 4 := by
    by_contra! h
    have la : 0 < x-a := by linarith only [u1,hit,x1]
    linarith only [mul_lt_mul_of_pos_right h la,mul_lt_mul_of_pos_left
      (show y-b < 2 by linarith only [miss,md]) (by linarith only [x1] : 0 < x),p,u1,hit,x1]
  linarith only [width,mul_le_mul_of_nonneg_left (show y+m-1 ≤ 9 by linarith only [y4,time])
    (sub_nonneg.mpr x1.le),x7]

lemma four_two {x y a b u v m : ℝ} (x1 : 1 < x) (x2 : x ≤ y)
    (p : a*y=x*b) (off : a ≤ x) (hit : u=a+2)
    (miss : v=b+2) (md : y+1 < v)
    (time : m ≤ 6) (reach : u*(y+1)-x*v < m*(v-y-1))
    (late : u+v+2+extra u v < y+m) (width : 2 < (x-1)*(y+m-1)) : False := by
  have gap : x-a ≤ y-b := by
    apply le_of_mul_le_mul_left _ (by linarith only [x1] : 0 < x)
    linarith only [p,mul_le_mul_of_nonneg_right x2 (sub_nonneg.mpr off)]
  have live : u+2*(y-x) < 6*(1-(y-b)) := by
    linarith only [reach,mul_le_mul_of_nonneg_right time (show 0 ≤ v-y-1 by linarith only [md]),
      p,congrArg (fun z => x*z) miss,congrArg (fun z => y*z) hit,miss,hit]
  have u2 : 2 < u := by linarith only [md,hit,miss,gap,x1]
  have ep : 0 ≤ extra u v := le_min (by linarith) (le_max_right _ _)
  have y2 : y ≤ 2 := by
    by_contra! h
    have e : 3-u ≤ extra u v :=
      le_min (by linarith only [u2]) ((show 3-u ≤ v-u by linarith only [md,h]).trans
        (le_max_left _ _))
    linarith only [late,md,time,e]
  have x8 : 7*x < 8 := by linarith only [live,x2,gap,hit,miss,ep,late,time]
  linarith only [width,mul_le_mul_of_nonneg_left
    (show y+m-1 ≤ 7 by linarith only [y2,time]) (sub_nonneg.mpr x1.le),x8]

theorem long_contact {n m i k : ℕ} {X Y B : Arm} (o : Assignment X Y (p Y))
    (b : Record X B i k) (good : p Y*i ≤ k) (time : m+1+i ≤ n)
    (big : 1 < Y.a) (inc : Y.a < B.a) (v : Y.b+1 < B.b) (two : k+2 ≤ i)
    (late : s B+2+extra B.a B.b < Y.b+m)
    (width : 2 < (Y.a-1)*(Y.b+m-1)) (pos : 0 < G m (D Y) B) :
    11 < n := by
  by_contra! small
  have win : (Y.b+1)*(B.a+B.b+m) < B.b*(Y.a+(Y.b+1)+m) :=
    reach m Y.a (Y.b+1) B.a B.b Y.ha (add_pos Y.hb one_pos) B.ha B.hb
      (by linarith only [inc,v]) pos
  have use : B.a*(Y.b+1)-Y.a*B.b < m*(B.b-Y.b-1) := by linarith only [win]
  have ord : X.a ≤ Y.a := by
    rw [← ps X,← ps Y,o.small]
    exact mul_le_mul_of_nonneg_left o.order (p_nonneg _)
  have pair : X.a*Y.b=Y.a*X.b := by
    have e := o.small
    rw [p,p,div_eq_div_iff (s_pos X).ne' (s_pos Y).ne'] at e
    unfold s at e
    linarith only [e]
  have bx := mul_le_mul_of_nonneg_right good (s_pos X).le
  have by' := mul_le_mul_of_nonneg_right good (s_pos Y).le
  have ex : p Y*s X = X.a := by rw [← o.small,ps]
  have ey := ps Y
  have x : (i:ℝ)*X.a ≤ k*(X.a+X.b) := by
    exact (show (i:ℝ)*X.a ≤ k*s X by linarith only [bx,congrArg (fun z => (i:ℝ)*z) ex])
  have y : (i:ℝ)*Y.a ≤ k*(Y.a+Y.b) := by
    exact (show (i:ℝ)*Y.a ≤ k*s Y by linarith only [by',congrArg (fun z => (i:ℝ)*z) ey])
  have hit := b.success
  have miss := record_loss b
  have k1 := b.count
  unfold s at late
  by_cases many : 5 ≤ i
  · have m5 : (m:ℝ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
    have ex0 : 0 ≤ extra B.a B.b := le_min B.ha.le (le_max_right _ _)
    have c : B.a < 2 := by linarith only [m5,ex0,late,v]
    have ki : k=1 := by
      have z : (k:ℝ) < 2 := by linarith only [c,hit,X.ha]
      have kn : k < 2 := by exact_mod_cast z
      omega
    subst k
    push_cast at x hit miss
    have i5 : (5:ℝ) ≤ i := by exact_mod_cast many
    have sb : 2*B.a ≤ B.b := by
      linarith only [hit,miss,x,i5,mul_le_mul_of_nonneg_right i5 X.ha.le,X.ha]
    have et : extra B.a B.b=B.a := min_eq_left ((show B.a ≤ B.b-B.a by linarith only [sb]).trans
      (le_max_left _ _))
    linarith only [et,late,v,big,inc,m5]
  rcases show (i=3 ∧ k=1) ∨ (i=4 ∧ k=1) ∨ (i=4 ∧ k=2) by omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · push_cast at hit miss x y
    exact three_counts big (by linarith only [y]) pair ord hit (by linarith only [x])
      (by linarith only [miss]) v (by exact_mod_cast (show m ≤ 7 by omega)) use late width
  · push_cast at hit miss x y
    exact four_one big (by linarith only [y]) pair ord hit (by linarith only [x])
      (by linarith only [miss]) v (by exact_mod_cast (show m ≤ 6 by omega)) late width
  push_cast at hit miss x y
  exact four_two big (by linarith only [y]) pair ord hit (by linarith only [miss]) v
    (by exact_mod_cast (show m ≤ 6 by omega)) use late width

end
end BerryBuffer
#print axioms BerryBuffer.long_contact

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The contact inequality also bounds the larger initial concentration.
namespace BerryBuffer
open BerryLow BerryWidth
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma contact_roof {n m i k : ℕ} {X Y B : Arm} (o : Assignment X Y (p Y))
    (b : Record X B i k) (good : p Y*i ≤ k) (time : m+1+i ≤ n)
    (big : 1 < Y.a) (inc : Y.a < B.a) (v : Y.b+1 < B.b) (two : k+2 ≤ i)
    (late : s B+2+extra B.a B.b < Y.b+m) (len : Span n (p Y)) :
    2*Y.a+8 < n := by
  have main := long_only o b good time big inc v two late
  have h10 : 10 < (n:ℝ) := by linarith
  have bound : ((n:ℝ)-4)*p Y ≤ 2 := by
    rcases len with e|e
    · exact e
    have u : (n:ℝ) ≤ 8 := by exact_mod_cast e
    linarith
  have third : 3*p Y ≤ 1 := by
    linarith only [bound,mul_le_mul_of_nonneg_right h10.le (p_nonneg Y)]
  have ey : p Y*s Y=Y.a := ps Y
  have ex : p Y*s X=X.a := by rw [← o.small,ps]
  have hi2 := mul_le_mul_of_nonneg_right third (s_pos Y).le
  have gap := mul_le_mul_of_nonneg_right third (sub_nonneg.mpr o.order)
  unfold s at ex ey hi2 gap late
  have above : 2*Y.a+1 ≤ B.b := by linarith only [v,hi2,ey]
  have tim : (m:ℝ)+1+i ≤ n := by exact_mod_cast time
  have i3 : 3 ≤ i := by have := b.count;omega
  have i3' : (3:ℝ) ≤ i := by exact_mod_cast i3
  have low : B.a+extra B.a B.b+3 < m := by linarith only [v,late]
  have sum : min (2*B.a) B.b ≤ B.a+extra B.a B.b := by
    unfold extra
    rw [← min_add_add_left]
    exact le_min (by linarith only [min_le_left (2*B.a) B.b])
      (by linarith only [min_le_right (2*B.a) B.b,le_max_left (B.b-B.a) 0])
  rcases le_total (2*B.a) B.b with l|l
  · rw [min_eq_left l] at sum
    by_cases h : 4 ≤ i
    · have h' : (4:ℝ) ≤ i := by exact_mod_cast h
      linarith only [h',sum,tim,low,inc]
    have c := b.count
    have eq : i=3 := by omega
    have ek : k=1 := by omega
    have u := b.success
    have w := record_loss b
    rw [ek,Nat.cast_one] at u
    rw [ek,eq,Nat.cast_one,Nat.cast_ofNat] at w
    linarith only [w,u,ey,ex,gap,v,low,sum,tim,i3']
  rw [min_eq_right l] at sum
  linarith only [above,low,sum,tim,i3']

theorem concentrated (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (length : Span n (p Y)) (size : (n:ℝ) ≤ 2*Y.a+8) : 0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply stair_prior o length
    intro m B i k b good time pos
    have kn : m < n := by omega
    have cmp := b.ge me good
    have mass : s (D Y) < s B := by
      by_contra! le
      have g := ih m kn B (D Y) le ((pD_lt Y).le.trans cmp)
        (shorter kn (p_nonneg _) (pD_lt Y).le length)
        ((show (m:ℝ) ≤ n by exact_mod_cast kn.le).trans size)
      rw [G_swap] at g
      exact pos.not_ge (neg_nonneg.mp g)
    by_contra! bad
    have late := late_only cmp pos bad
    have lp : s Y < s B := by rw [sD] at mass;linarith
    have inc : Y.a < B.a := by
      rw [← ps Y,← ps B]
      exact (mul_lt_mul_of_pos_left lp (p_pos Y)).trans_le
        (mul_le_mul_of_nonneg_right cmp (s_pos B).le)
    have v : Y.b+1 < B.b :=
      lt_of_not_ge (fun h => pos.not_ge (G_bad m (A:=D Y) (B:=B) inc.le h))
    have prior : U.b ≤ Y.b := by
      have t := mul_le_mul_of_nonneg_left o.order (q_nonneg Y)
      have a : p Y*s U=U.a := by rw [← o.small,ps]
      have y := ps Y
      unfold s at t a y
      linarith only [t,a,y]
    have two : k+2 ≤ i := by
      have t : (k:ℝ)+1 < i := by linarith only [prior,v,record_loss b]
      have h : k+1 < i := by exact_mod_cast t
      omega
    have big := (necessity o b good time lp.le pos bad).1
    exact (contact_roof o b good time big inc v two late length).not_ge size

theorem large_second (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (len : ((n:ℝ)-4)*(c/(c+d)) ≤ 2)
    (large : (n:ℝ)*((n:ℝ)-8) ≤ 2*(c+d)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  rcases le_or_gt ((n:ℝ)*(c/(c+d))) 1 with low|high
  · exact uniform_low n a b c d ha hb hc hd hm he low
  have t : c+d < (n:ℝ)*c := by
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)] at high
    linarith
  have e : (n:ℝ) ≤ 2*c+8 := by
    by_contra! k
    linarith only [t,large,mul_le_mul_of_nonneg_left k.le (Nat.cast_nonneg (α:=ℝ) n)]
  exact sub_nonneg.mp (concentrated n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he (Or.inl len) e)

end
end BerryBuffer
#print axioms BerryBuffer.contact_roof
#print axioms BerryBuffer.large_second

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Integer count spacing at the first failure that crosses the reference mean.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le finite_range)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

variable {X Y A B C Z : Arm} {i j k l n h : ℕ} {r : ℝ}

def Space (n : ℕ) (r : ℝ) := ∃ w : ℕ, n ≤ 2*w+5 ∧ r*w ≤ 1

lemma space_floor (n : ℕ) (r : ℝ) (nn : 0 ≤ r) :
    Space n r ↔ r*(((n-4)/2 : ℕ):ℝ) ≤ 1 := by
  constructor
  · rintro ⟨z,h,u⟩
    exact (mul_le_mul_of_nonneg_left (show (((n-4)/2 : ℕ):ℝ) ≤ z by
      exact_mod_cast (show (n-4)/2 ≤ z by omega)) nn).trans u
  exact fun h => ⟨(n-4)/2,by omega,h⟩

lemma space_short {m : ℕ} {q : ℝ} (e : m < n) (le : q ≤ r) (w : Space n r) :
    Space m q := by
  obtain ⟨k,h,u⟩ := w
  exact ⟨k,by omega,(mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans u⟩

lemma space_time (o : Assignment X Y r) (c : Record Y C i k)
    (hi : (k:ℝ) < r*i) (w : Space n r) : n < 2*i+4 := by
  obtain ⟨z,nz,zp⟩ := w
  have cut : (z:ℝ) < i := by
    apply lt_of_mul_lt_mul_left _ o.pos.le
    exact zp.trans_lt ((show (1:ℝ) ≤ k by exact_mod_cast c.count).trans_lt hi)
  have l : z < i := by exact_mod_cast cut
  omega

lemma space_counts (o : Assignment X Y r) (a : Record Y C i k)
    (b : Record X B j l) (hi : (k:ℝ) < r*i) (hj : r*j ≤ l)
    (t : h+i+j ≤ n) (range : Space n r) :
    h+i+j ≤ 2*i+4 ∧
    (i < j → 0 < h → j-l > i-k → h=1 ∧
      (j=i+2 ∧ l=k+1 ∧ 2*k+1 ≤ i ∨ i=2 ∧ j=5 ∧ k=1 ∧ l=3)) := by
  have k1 := a.count
  have ki := a.limit
  have lj := b.limit
  have klt : k < i := by
    have lt := hi.trans_le (show r*(i:ℝ) ≤ i by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right o.lt.le (Nat.cast_nonneg (α:=ℝ) i))
    exact_mod_cast lt
  have lim := space_time o a hi range
  refine ⟨by omega,?_⟩
  intro ij h1 more
  have lgt : k < l := by
    have lt := hi.trans_le ((mul_le_mul_of_nonneg_left
      (show (i:ℝ) ≤ j by exact_mod_cast ij.le) o.pos.le).trans hj)
    exact_mod_cast lt
  have det : k*j < l*i := by
    have j0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have v : (k:ℝ)*j < l*(i:ℝ) := by
      linarith only [mul_lt_mul_of_pos_right hi j0,mul_le_mul_of_nonneg_right hj
        (Nat.cast_nonneg (α:=ℝ) i)]
    exact_mod_cast v
  by_cases s : j=i+2
  · have e : l=k+1 := by omega
    rw [s,e,Nat.mul_add,Nat.add_mul,one_mul] at det
    omega
  omega

theorem space_cross (o : Assignment X Y r) (a : Record Y C i k) (b : Record X B j l)
    (hi : (k:ℝ) < r*i) (hj : r*j ≤ l) (t : h+i+j ≤ n) (range : Space n r) :
    G h C B ≤ 0 := by
  have order := (a.lt o.large hi).le.trans (b.ge o.small hj)
  obtain ⟨time,limit⟩ := space_counts o a b hi hj t range
  rcases le_or_gt (s B) (s C) with mass|mass
  · have short : s B+h ≤ s C+4 := by
      rw [a.mass,b.mass]
      have u : (h:ℝ)+i+j ≤ 2*i+4 := by exact_mod_cast time
      linarith only [u,o.order]
    rw [G_swap]
    exact neg_nonpos.mpr (sub_nonneg.mpr (finite_range h B.a B.b C.a C.b
      B.ha B.hb C.ha C.hb mass order short))
  have ij : i < j := by
    rw [a.mass,b.mass] at mass
    have e : (i:ℝ) < j := by linarith only [mass,o.order]
    exact_mod_cast e
  rcases Nat.eq_zero_or_pos h with rfl|pos
  · rw [G_zero];exact sub_nonpos.mpr order
  rcases le_or_gt (j-l) (i-k) with count|count
  · have w : C.a ≤ B.a := by
      rw [← ps C,← ps B]
      exact mul_le_mul order mass.le (s_pos C).le (p_nonneg B)
    apply G_bad h w
    have ca : C.b = (1-r)*s Y+((i:ℝ)-k) := by
      have one : Y.a=r*s Y := by rw [← o.large,ps]
      have e := a.mass
      change C.a+C.b = s Y+i at e
      linarith only [one,e,a.success]
    have cb : B.b = (1-r)*s X+((j:ℝ)-l) := by
      have one : X.a=r*s X := by rw [← o.small,ps]
      have e := b.mass
      change B.a+B.b = s X+j at e
      linarith only [one,e,b.success]
    rw [ca,cb]
    exact add_le_add (mul_le_mul_of_nonneg_left o.order (sub_nonneg.mpr o.lt.le))
      (by simpa only [Nat.cast_sub a.limit,Nat.cast_sub b.limit] using
        (show ((j-l:ℕ):ℝ) ≤ ((i-k:ℕ):ℝ) by exact_mod_cast count))
  obtain ⟨rfl,cases⟩ := limit ij pos count
  exact two_pulls C B order (shifted_win o a b hj cases)

lemma space_branch (o : Assignment X Y r) (range : Space n r)
    (ih : Legs n h X Y r)
    (a : Record X A i k) (c : Record Y C i k)
    (b : Record X B j l) (z : Record Y Z j l) (hi : r*i ≤ k) (hj : r*j ≤ l)
    (time : h+1+i+j ≤ n) :
    posAvg h C B ≤ posAvg h A Z := by
  have u : J h (W C) B ≤ J h (W A) Z :=
    max_le_max_right _ (ih _ _ _ _ _ _ _ _ a.up c.up b z
      (by push_cast;linarith only [hi,o.lt]) hj (by omega))
  have d : J h (D C) B ≤ J h (D A) Z := by
    rcases le_or_gt (r*((i+1:ℕ):ℝ)) (k:ℝ) with stay|drop
    · exact max_le_max_right _ (ih _ _ _ _ _ _ _ _ a.down c.down b z stay hj (by omega))
    have zero := space_cross o c.down b drop hj (show h+(i+1)+j ≤ n by omega) range
    exact max_le (zero.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
  exact avg_le (p_nonneg C) (p_lt C).le (Record.lead_order o a c hi) u d (J_order _ _ _)

theorem space_matched (o : Assignment X Y r) (range : Space n r) (h : ℕ) : Legs n h X Y r := by
  induction h with
  | zero =>
    intro A C B Z i k j l a c b z hi hj _
    rw [G_zero,G_zero]
    exact sub_le_sub (Record.lead_order o a c hi) (Record.lead_order o b z hj)
  | succ h ih =>
    intro A C B Z i k j l a c b z hi hj time
    have left := space_branch o range ih a c b z hi hj time
    have right := space_branch o range ih b z a c hj hi (by omega)
    rw [G_succ,G_succ,← gain_exchange,← gain_exchange]
    exact sub_le_sub left right

lemma space_drop (o : Assignment X Y r) (range : Space n r) (c : Record Y C i k)
    (drop : (k:ℝ)<r*i) (time : h+i ≤ n) : G h C X ≤ 0 := by
  have m : s X ≤ s C := by rw [c.mass];linarith only [o.order,Nat.cast_nonneg (α:=ℝ) i]
  have cap := space_time o c drop range
  have lim : h+i ≤ 2*i+4 := by omega
  have short : s X+h ≤ s C+4 := by
    rw [c.mass]
    have h' : (h:ℝ)+i ≤ 2*i+4 := by exact_mod_cast lim
    linarith only [h',o.order]
  rw [G_swap]
  exact neg_nonpos.mpr (sub_nonneg.mpr (finite_range h X.a X.b C.a C.b X.ha X.hb C.ha C.hb m
    ((c.lt o.large drop).le.trans_eq o.small.symm) short))

theorem space_axis (o : Assignment X Y r) (range : Space n r) (safe : Enough n X Y r)
    (a : Record X A i k) (c : Record Y C i k) (hi : r*i ≤ k) (time : h+i ≤ n) :
    J h C X ≤ J h A Y := by
  induction h generalizing A C i k with
  | zero =>
    unfold J
    rw [G_zero,G_zero,o.small,o.large]
    exact max_le_max_right _ (sub_le_sub (Record.lead_order o a c hi) le_rfl)
  | succ h ih =>
    have u := ih a.up c.up (by push_cast;linarith only [hi,o.lt]) (by omega)
    have d : J h (D C) X ≤ J h (D A) Y := by
      rcases le_or_gt (r*((i+1:ℕ):ℝ)) (k:ℝ) with stay|drop
      · exact ih a.down c.down stay (by omega)
      have v := space_drop o range c.down drop (show h+(i+1)≤n by omega)
      exact max_le (v.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h A Y :=
      avg_le (p_nonneg C) (p_lt C).le (Record.lead_order o a c hi) u d (J_order h A Y)
    have both := space_matched o range h _ _ _ _ _ _ _ _ a c (Record.first X) (Record.first Y)
      hi (by simpa using o.lt.le) (by omega)
    have neg : p Y * F h A (W Y) ≤ negAvg h C X := by
      rw [o.large,← o.small]
      exact (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg both))
        (p_nonneg X)).trans (F_cost h C X)
    rcases le_or_gt (G h (D Y) A) 0 with nonpos|strict
    · have f : F h A (D Y) = 0 := by rw [F_swap,J,max_eq_right nonpos]
      have cost : negAvg h A Y ≤ negAvg h C X := by
        rw [negAvg,f,mul_zero,add_zero]
        exact neg
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos cost
    have cost := safe h A i k a hi time strict
    rw [← F_swap h A (W Y),← gain_exchange] at cost
    have gone : G (h+1) C X ≤ 0 := by rw [G_succ];exact sub_nonpos.mpr (pos.trans (cost.trans neg))
    exact max_le (gone.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

theorem space_prior (o : Assignment X Y r) (range : Space n r) (safe : Enough n X Y r) :
    0 ≤ G n X Y := by
  suffices all : ∀ h : ℕ, h ≤ n → 0 ≤ G h X Y from all n le_rfl
  intro h
  induction h with
  | zero => intro _; rw [G_zero,o.small,o.large,sub_self]
  | succ h ih =>
    intro le
    have v : 0 ≤ G h X (D Y) := (ih (by omega)).trans
      (G_anti h X (B:=D Y) (C:=Y) le_rfl (le_add_of_nonneg_right zero_le_one))
    have a := space_axis o range safe (Record.first X) (Record.first Y) (by simpa using o.lt.le) le
    rw [G_succ,posAvg,negAvg,F_eq h v,mul_zero,add_zero,F_swap,o.small,o.large]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a o.pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o.lt.le) (J_nonneg _ _ _))))

theorem by_space (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (length : Space n (p Y))
    (region : 11 < n → 1 < Y.a → Y.a+9 < n →
      (Y.a-1)*(Y.b+n-5) ≤ 2 ∨ (Y.a-1)*((n:ℝ)-3) ≤ 1) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply space_prior o length
    intro m B i k b good time pos
    have kn : m < n := by omega
    have kl : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1≤n by omega)
    have cmp := b.ge me good
    have mass : s (D Y) < s B := by
      by_contra! le
      have g := ih m kn B (D Y) le ((pD_lt Y).le.trans cmp)
        (space_short kn (pD_lt Y).le length) (by
          intro twelve high l
          have c : 1 < Y.a := high
          have y : Y.a+9 < m := l
          change (Y.a-1)*(Y.b+1+(m:ℝ)-5) ≤ 2 ∨ (Y.a-1)*((m:ℝ)-3) ≤ 1
          rcases region (twelve.trans kn) c (by linarith only [y,kl]) with e|e
          · left;linarith only [e,mul_le_mul_of_nonneg_left kl (sub_nonneg.mpr c.le)]
          right
          linarith only [e,mul_le_mul_of_nonneg_left
            (show (m:ℝ) ≤ n by linarith only [kl]) (sub_nonneg.mpr c.le)])
      rw [G_swap] at g
      exact pos.not_ge (neg_nonneg.mp g)
    by_contra! bad
    have late := late_only cmp pos bad
    have sb : s Y ≤ s B := by rw [sD] at mass; linarith
    have inc : Y.a < B.a := by
      rw [← ps Y,← ps B]
      have lp : s Y < s B := by rw [sD] at mass; linarith
      exact (mul_lt_mul_of_pos_left lp (p_pos Y)).trans_le
        (mul_le_mul_of_nonneg_right cmp (s_pos B).le)
    have v : Y.b+1 < B.b :=
      lt_of_not_ge (fun h => pos.not_ge (G_bad m (A:=D Y) (B:=B) inc.le h))
    have prior : U.b ≤ Y.b := by
      have t := mul_le_mul_of_nonneg_left o.order (q_nonneg Y)
      have a : p Y*s U=U.a := by rw [← o.small,ps]
      have y := ps Y
      unfold s at t a y
      linarith only [t,a,y]
    have two : k+2 ≤ i := by
      have t : (k:ℝ)+1 < i := by linarith only [prior,v,record_loss b]
      have h : k+1 < i := by exact_mod_cast t
      omega
    obtain ⟨big,width,small⟩ := necessity o b good time sb pos bad
    have lo := long_only o b good time big inc v two late
    have twelve := long_contact o b good time big inc v two late width pos
    rcases region twelve big lo with win|cnt
    · have u := b.count
      have e : (m:ℝ)+4 ≤ n := by exact_mod_cast (show m+4 ≤ n by omega)
      linarith only [win,width,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr big.le)]
    exact small.not_ge cnt


theorem discrete_window (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (band : (((n-4)/2 : ℕ):ℝ)*c ≤ c+d)
    (scope : n ≤ 11 ∨ c ≤ 1 ∨ (n:ℝ) ≤ c+9 ∨ (c-1)*(d+n-5) ≤ 2 ∨
      (c-1)*((n:ℝ)-3) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have q : Space n (c/(c+d)) := by
    rw [space_floor _ _ (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [band]
  apply sub_nonneg.mp
  refine by_space n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he q ?_
  intro n11 c1 lo
  change 1 < c at c1
  change c+9 < n at lo
  exact ((scope.resolve_left n11.not_ge).resolve_left c1.not_ge).resolve_left lo.not_ge

theorem twelve_low (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (hn : n ≤ 11) (low : 2*c ≤ d) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  refine discrete_window n a b c d ha hb hc hd hm he ?_ (Or.inl hn)
  have h : (((n-4)/2 : ℕ):ℝ) ≤ 3 := by exact_mod_cast (show (n-4)/2 ≤ 3 by omega)
  linarith only [low,mul_le_mul_of_nonneg_right h hc.le]

end
end BerryBuffer
#print axioms BerryBuffer.space_cross
#print axioms BerryBuffer.discrete_window
#print axioms BerryBuffer.twelve_low


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The inequalities below concern a least counterexample to the unrestricted
-- finite-horizon problem. No assumption is made about the action at a tie.
namespace BerryBuffer
open BerryLow BerryWidth
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (finite_range)
noncomputable section

def PriorCorrect (n : ℕ) : Prop :=
  ∀ m < n, ∀ X Y : Arm, s X ≤ s Y → p Y ≤ p X → 0 ≤ G m X Y

def Fails (n : ℕ) : Prop := ∃ X Y : Arm, s X ≤ s Y ∧ p Y ≤ p X ∧ G n X Y < 0

lemma least_fail (bad : ¬ BerryConnect.Full) :
    ∃ n : ℕ, PriorCorrect n ∧ ∃ X Y : Arm, Assignment X Y (p Y) ∧
      s X < s Y ∧ G n X Y < 0 := by
  classical
  have w : ∃ n, Fails n := by
    unfold BerryConnect.Full at bad
    push Not at bad
    obtain ⟨n,a,b,c,d,ha,hb,hc,hd,hm,he,g⟩ := bad
    exact ⟨n,⟨a,b,ha,hb⟩,⟨c,d,hc,hd⟩,hm,he,sub_neg.mpr g⟩
  let n := Nat.find w
  obtain ⟨A,Y,ord,o,neg⟩ := Nat.find_spec w
  obtain ⟨X,eq,mp,xa,xb⟩ := lower_arm o
  have z : G n X Y < 0 := (G_mono n Y xa xb).trans_lt neg
  have lt : s X < s Y := by
    rcases (eq.le.trans ord).eq_or_lt with e|e
    · have u : X.a=Y.a := by rw [← ps X,← ps Y,mp,e]
      have v : X.b=Y.b := by unfold s at e;linarith only [u,e]
      unfold G at z
      rw [u,v,OMA.R_finance_berry_two_armed_bandit_R3.equal_actions,sub_self] at z
      exact (lt_irrefl _ z).elim
    exact e
  refine ⟨n,?_,X,Y,⟨lt.le,mp,rfl⟩,lt,z⟩
  intro m mn U V a b
  exact le_of_not_gt fun g => Nat.find_min w mn (show Fails m from ⟨U,V,a,b,g⟩)

lemma original_lower {n : ℕ} {X Y : Arm} (o : Assignment X Y (p Y))
    (bad : G n X Y < 0) : 1 < n*p Y ∧ s Y+4 < s X+n := by
  constructor
  · by_contra! small
    rw [mul_comm] at small
    exact bad.not_ge (low_gap n o.order o.small.ge small)
  by_contra! small
  exact bad.not_ge (sub_nonneg.mpr (finite_range n X.a X.b Y.a Y.b
    X.ha X.hb Y.ha Y.hb o.order o.small.ge small))

lemma trace_in_space {n : ℕ} {X Y : Arm} (o : Assignment X Y (p Y))
    (len : Space n (p Y)) (early : PriorCorrect n) (bad : G n X Y < 0) :
    Trace n X Y := by
  by_contra none
  apply bad.not_ge
  apply space_prior o len
  intro m B i k b good time pos
  have cmp := b.ge o.small good
  have mass : s (D Y) < s B := by
    by_contra! le
    have g := early m (by omega) B (D Y) le ((pD_lt Y).le.trans cmp)
    rw [G_swap] at g
    exact pos.not_ge (neg_nonneg.mp g)
  by_contra! fail
  exact none (extract_trace o b good time mass pos fail)

/-- One oriented loss after an untouched swing, with an integer record
on the opposing arm. The number of pulls is m+1 at both success states. -/
def Turn (m : ℕ) (Y B : Arm) : Prop :=
  0 < G m (D Y) B ∧ G m Y (W B)<0 ∧
    p Y * G m (W Y) B < p B * (-G m Y (W B))

lemma shift_bound {m : ℕ} {Y B : Arm} (swing : Turn m Y B) (p0 : p Y ≤ p B) :
    s B+2+extra B.a B.b < Y.b+m := by
  obtain ⟨pos,opp,fail⟩ := swing
  apply late_only p0 pos
  refine lt_of_lt_of_le ?_ (F_cost m Y B)
  rw [J_eq _ (pos.le.trans (G_order m Y B)),F,max_eq_left (neg_nonneg.mpr opp.le)]
  exact fail

lemma translate {m : ℕ} {Y B : Arm} (swing : Turn m Y B) (lower : Y.a < B.a)
    (v : Y.b+1 < B.b) :
    B.a*(Y.b+1) - Y.a*B.b < m*(B.b-Y.b-1) := by
  have e : (Y.b+1)*(B.a+B.b+m) < B.b*(Y.a+(Y.b+1)+m) :=
    reach m Y.a (Y.b+1) B.a B.b Y.ha (add_pos Y.hb one_pos) B.ha B.hb
      (by linarith only [v,lower]) swing.1
  linarith only [e]

theorem compact_window {n : ℕ} {X Y : Arm} (o : Assignment X Y (p Y))
    (len : Span n (p Y)) (early : PriorCorrect n) (bad : G n X Y < 0) :
    12 ≤ n ∧ 2*Y.a+8 < n ∧ (n:ℝ)-4 < 2*s Y ∧ 2*s Y < (n:ℝ)*(n-8) ∧
    1 < (Y.a-1)*((n:ℝ)-3) ∧ 2 < (Y.a-1)*(Y.b+n-5) := by
  obtain ⟨m,i,k,B,mp,time,two,b,good,inc,v,big,width,cnt,_,swing⟩ :=
    first_trace o len early bad
  have sl := shift_bound (show Turn m Y B from swing) (b.ge o.small good)
  have long := long_contact o b good time big inc v two sl width swing.1
  have size := contact_roof o b good time big inc v two sl len
  have ld : ((n:ℝ)-4)*p Y ≤ 2 := len.resolve_right (by omega)
  have y0 := (original_lower o bad).1
  have k1 := b.count
  have ht : (m:ℝ)+4 ≤ n := by exact_mod_cast (show m+4≤n by omega)
  refine ⟨long,size,?_,?_,cnt,?_⟩
  · have hi : ((n:ℝ)-4)*Y.a ≤ 2*s Y := by
      linarith only [mul_le_mul_of_nonneg_right ld (s_pos Y).le,congrArg (fun z => ((n:ℝ)-4)*z) (ps Y)]
    have hn : (11:ℝ)<n := by exact_mod_cast long
    linarith only [hi,mul_lt_mul_of_pos_left big (show 0<(n:ℝ)-4 by linarith only [hn])]
  · linarith only [mul_lt_mul_of_pos_right y0 (s_pos Y),
      congrArg (fun z => (n:ℝ)*z) (ps Y),mul_le_mul_of_nonneg_left size.le (Nat.cast_nonneg (α:=ℝ) n)]
  linarith only [width,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr big.le)]

end
end BerryBuffer
#print axioms BerryBuffer.least_fail
#print axioms BerryBuffer.trace_in_space
#print axioms BerryBuffer.compact_window
