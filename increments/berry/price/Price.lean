import AllGates

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

/-- The terminal test can retain the other arm's actual mean, instead of
maximizing over the entire unit interval. -/
private lemma off_corner {A B : Arm} (ord : s A ≤ s B)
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

/-- Past the corner the cost of an observation is affine. The extremal
term is charged to the actual probability, with its actual denominator. -/
lemma last_price {A B : Arm} (base : 1 ≤ A.a) (ord : s A ≤ s B)
    (charge : (A.a-1)*(s A+1)*p B ≤ A.a*(A.a+1)) : Lt 0 A B ≤ 0 := by
  have hs := s_pos A
  have ht := s_pos B
  rcases le_total (p (D B)) (p A) with low|high
  · have lag : p B-p (D B) ≤ 1/s A := by
      rw [moveD]
      exact (div_le_div_of_nonneg_right (p_lt B).le (add_pos ht one_pos).le).trans
        (div_le_div_of_nonneg_left zero_le_one hs (by linarith only [ord]))
    have bound : s A*p B ≤ A.a+1 := by
      linarith only [ps A,mul_le_mul_of_nonneg_left
        (show p B-p A ≤ 1/s A by linarith only [low,lag]) hs.le,
        show s A*(1/s A)=1 by field_simp]
    apply off_corner ord
    linarith only [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr base),p_nonneg B]
  have exactCost : negAvg 0 A B = p B-p A := by
    have l : p A ≤ p (W B) := high.trans ((pD_lt B).le.trans (p_ltW B).le)
    rw [negAvg,F,F,G_zero,G_zero,neg_sub,neg_sub,max_eq_left (sub_nonneg.mpr l),
      max_eq_left (sub_nonneg.mpr high)]
    linarith only [p_avg B]
  have main (z : ℝ) (h : (A.a-1)*(s A+1)*z ≤ A.a*(A.a+1)) :
      z-p A-p A*(p (W A)-z)-(1+1/s A)*(z-p (D A)) ≤ 0 := by
    rw [pW,pD]
    unfold p
    field_simp
    linarith only [h]
  have price := main _ charge
  have lo : p B-p (D A) ≤ F 0 (D A) B := by
    rw [F,G_zero,neg_sub];exact le_max_left _ _
  unfold Lt
  rw [F_J 0 (W A) B,G_zero,exactCost]
  linarith only [price,mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+1/s A by positivity)]

/-- z is the surplus of successes on B. w is one plus the failures on A.
The joint restriction z+w ≤ L records that an observation is used just once. -/
def Paid (a R L : ℝ) : Prop :=
  ∀ z w : ℝ, 0 ≤ z → z ≤ R → 0 ≤ w → z+w ≤ L →
    (a-1)*z*w ≤ 2*a*(a+z+w)

lemma Paid.cut {a R L R' L' : ℝ} (h : Paid a R L) (r : R' ≤ R) (l : L' ≤ L) :
    Paid a R' L' := fun z w p q t u => h z w p (q.trans r) t (u.trans l)

lemma bill {A B : Arm} (base : 1 ≤ A.a) (inc : A.a ≤ B.a) (sep : A.b+1 ≤ B.b)
    (cap : (A.a-1)*(B.a-A.a)*(A.b+1) ≤ 2*A.a*(A.a+(B.a-A.a)+(A.b+1))) :
    Lt 0 A B ≤ 0 := by
  have hb := A.hb
  have hc := B.ha
  have higher : p B ≤ B.a/(B.a+(A.b+1)) :=
    div_le_div_of_nonneg_left hc.le (by positivity) (show B.a+(A.b+1) ≤ s B by unfold s; linarith only [sep])
  apply last_price base (add_le_add inc (by linarith only [sep]))
  apply le_trans (mul_le_mul_of_nonneg_left higher (mul_nonneg
    (sub_nonneg.mpr base) (add_pos (s_pos A) one_pos).le))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold s
  linarith only [cap]

theorem paid_gain (m : ℕ) {A B : Arm} (base : 1 ≤ A.a) (inc : A.a ≤ B.a)
    (sep : A.b+1 ≤ B.b)
    (cap : Paid A.a (B.a-A.a+m) (B.a-A.a+m+(A.b+1))) :
    Lk m A B ≤ 0 ∧ gain m A B := by
  induction m generalizing A B with
  | zero =>
    rw [Nat.cast_zero,add_zero] at cap
    exact combined (bill base inc sep (cap _ _ (sub_nonneg.mpr inc) le_rfl
      (add_pos A.hb one_pos).le le_rfl))
  | succ m ih =>
    rw [Nat.cast_succ] at cap
    have prev : gain m (D A) B := by
      rcases le_total (A.b+1+1) B.b with h|h
      · exact (ih (A:=D A) (B:=B) base inc h
          (cap.cut (by change B.a-A.a+(m:ℝ) ≤ _;linarith)
            (by change B.a-A.a+(m:ℝ)+(A.b+1+1) ≤ _;linarith))).2
      exact gain_weak (G_bad m (A:=D (D A)) (B:=B) inc h)
    have up := (ih (A:=A) (B:=W B) base (inc.trans (le_add_of_nonneg_right zero_le_one)) sep
      (cap.cut (by change B.a+1-A.a+(m:ℝ) ≤ _;linarith)
        (by change B.a+1-A.a+(m:ℝ)+(A.b+1) ≤ _;linarith))).1
    have down := (ih (A:=A) (B:=D B) base inc (sep.trans (le_add_of_nonneg_right zero_le_one))
      (cap.cut (by change B.a-A.a+(m:ℝ) ≤ _;linarith)
        (by change B.a-A.a+(m:ℝ)+(A.b+1) ≤ _;linarith))).1
    apply combined
    rw [split_potential]
    have hs := s_pos A
    have d := J_order m (W A) B
    rw [show D (W A)=W (D A) from rfl] at d
    unfold gain at prev
    exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr (le_trans
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (p_nonneg B) up)
        (mul_nonpos_of_nonneg_of_nonpos (q_nonneg B) down))
      (mul_nonneg (by positivity) (sub_nonneg.mpr prev))))
      (mul_nonneg (mul_nonneg (p_nonneg A) (p_nonneg (W A))) (sub_nonneg.mpr d)))

lemma simple_paid {a R L : ℝ} (base : 1 ≤ a) (h : (a-1)*R ≤ 2*a) : Paid a R L := by
  intro z w zp zr wp _
  have ha : 0 ≤ a := zero_le_one.trans base
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left zr (sub_nonneg.mpr base)).trans h) wp).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg ha zp)) (by positivity))

/-- The joint bound gives a single maximum over a clipped quadratic. -/
lemma exact_paid {a R L : ℝ} (base : 1 ≤ a) (r : 0 ≤ R) (l : 0 ≤ L) :
    Paid a R L ↔ (a-1)*min R (L/2)*(L-min R (L/2)) ≤ 2*a*(a+L) := by
  have ha : 0 < a := zero_lt_one.trans_le base
  let v := min R (L/2)
  have vp : 0 ≤ v := le_min r (by positivity)
  have vl : v ≤ L/2 := min_le_right _ _
  constructor
  · intro paid
    have h := paid v (L-v) vp (min_le_left _ _) (by linarith only [vl,l]) (by linarith)
    change (a-1)*v*(L-v) ≤ _
    linarith only [h]
  intro price z w zp zr wp lim
  change (a-1)*v*(L-v) ≤ _ at price
  have maxp : z*(L-z) ≤ v*(L-v) := by
    unfold v
    rcases le_total R (L/2) with e|e
    · rw [min_eq_left e]
      linarith only [mul_nonneg (sub_nonneg.mpr zr)
        (show 0 ≤ L-z-R by linarith only [zr,e])]
    rw [min_eq_right e]
    linarith only [sq_nonneg (z-L/2)]
  have cap : (a-1)*z*(L-z) ≤ 2*a*(a+L) := by
    linarith only [price,mul_le_mul_of_nonneg_left maxp (sub_nonneg.mpr base)]
  rcases le_total ((a-1)*z) (2*a) with cheap|dear
  · exact (mul_le_mul_of_nonneg_right cheap wp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg ha.le zp)) (by positivity))
  linarith only [cap,mul_nonneg (sub_nonneg.mpr dear) (show 0 ≤ L-z-w by linarith only [lim])]

end
end BerryBuffer
#print axioms BerryBuffer.last_price
#print axioms BerryBuffer.paid_gain
#print axioms BerryBuffer.simple_paid
#print axioms BerryBuffer.exact_paid

namespace BerryBuffer
open BerryLow
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

/-- A sharper test for the exceptional pair, with no assumption on its mean. -/
theorem paid_at_contact (m : ℕ) (A B : Arm) (big : 1 < A.a)
    (inc : A.a ≤ B.a) (sep : A.b+1 ≤ B.b) (pos : 0 < G m (D A) B)
    (paid : Paid A.a (B.a-A.a+m) (B.a-A.a+m+(A.b+1))) :
    p B*(-G m A (W B)) ≤ p A*G m (W A) B := by
  have safe := gain_cost (paid_gain m big.le inc sep paid).2 pos
  rw [J_eq _ (pos.le.trans (G_order m A B))] at safe
  have low : -G m A (W B) ≤ F m A (W B) := le_max_left _ _
  exact (mul_le_mul_of_nonneg_left low (p_nonneg B)).trans ((F_cost m A B).trans safe)

/-- At a failure the entire omitted domain is tested by one explicit scalar. -/
theorem charge_necessary (m : ℕ) (A B : Arm) (big : 1 < A.a)
    (inc : A.a ≤ B.a) (sep : A.b+1 ≤ B.b) (pos : 0 < G m (D A) B)
    (neg : p A*G m (W A) B < p B*(-G m A (W B))) :
    let R := B.a-A.a+m
    let L := R+(A.b+1)
    let h := min R (L/2)
    2*A.a*(A.a+L) < (A.a-1)*h*(L-h) ∧ 2*A.a < (A.a-1)*R := by
  dsimp only
  have z := add_nonneg (sub_nonneg.mpr inc) (Nat.cast_nonneg (α:=ℝ) m)
  have w := add_nonneg z (add_pos A.hb one_pos).le
  have no : ¬Paid A.a (B.a-A.a+m) (B.a-A.a+m+(A.b+1)) :=
    fun cost => neg.not_ge (paid_at_contact m A B big inc sep pos cost)
  exact ⟨lt_of_not_ge (fun h => no ((exact_paid big.le z w).mpr h)),
    lt_of_not_ge (fun h => no (simple_paid big.le h))⟩

/-- An initial cap that works directly with the real-valued history bound. -/
theorem price_arms (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (len : p Y*n ≤ 2) (cap : 1 < Y.a → Paid Y.a ((n:ℝ)-2) (Y.b+n-1)) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    apply le_trans _ (G_mono n Y ua ub)
    apply equal_safe n o _ len
    rcases le_or_gt Y.a 1 with small|big
    · exact SafeGain.of_unit n o small
    intro m B C i e time pos
    have kn : m < n := by
      have l : (m:ℝ) < n := by linarith only [time,e.count]
      exact_mod_cast l
    have cmp := right_lead e o
    have mass : s (D Y) < s B := by
      by_contra! low
      have lt := (mul_le_mul (pD_lt Y).le
        (show (m:ℝ) ≤ n by exact_mod_cast kn.le) (Nat.cast_nonneg _) (p_nonneg Y)).trans len
      have h := ih m kn B (D Y) low ((pD_lt Y).le.trans cmp) lt (by
        intro _
        change Paid Y.a ((m:ℝ)-2) (Y.b+1+m-1)
        exact (cap big).cut (by linarith only [time,e.count]) (by linarith only [time,e.count]))
      rw [G_swap] at h
      exact pos.not_ge (neg_nonneg.mp h)
    have inc : Y.a ≤ B.a := by
      rw [← ps Y,← ps B]
      exact mul_le_mul cmp (show s Y ≤ s B by rw [sD] at mass;linarith) (s_pos Y).le (p_nonneg B)
    have sep : Y.b+1 ≤ B.b := le_of_not_gt (fun h =>
      pos.not_ge (G_bad m (A:=D Y) (B:=B) inc h.le))
    have bud : B.a-Y.a+(m:ℝ) ≤ (n:ℝ)-2 := by
      have l := e.left
      have z := o.order
      unfold s at l z
      linarith only [l,z,time,sep]
    exact gain_cost (paid_gain m big.le inc sep
      ((cap big).cut bud (by linarith only [bud]))).2 pos

theorem price_real (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b))
    (len : (n:ℝ)*(c/(c+d)) ≤ 2) (size : (c-1)*((n:ℝ)-4) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply sub_nonneg.mp
  exact price_arms n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ hm he (by rw [mul_comm];exact len)
    (fun big => simple_paid big.le (show (c-1)*((n:ℝ)-2) ≤ 2*c by linarith only [size]))

end
end BerryBuffer
#print axioms BerryBuffer.paid_at_contact
#print axioms BerryBuffer.charge_necessary
#print axioms BerryBuffer.price_arms
#print axioms BerryBuffer.price_real
