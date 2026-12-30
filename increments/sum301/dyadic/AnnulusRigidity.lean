import DirectDyadic

/-!
# Rigidity of counts on consecutive multiplicative intervals

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
For a nondecreasing real function on the naturals put I(x) = F(2x) - F(x).
A common positive limit of I(2x)/I(x) along x=b·10ⁿ, for each b>0,
excludes any recurring decimal interval of constancy. No density or
exponential growth assumption is used. Division is real division.
-/

namespace Sum301.Annulus
open Filter Topology
open OMA.R_oeis_a301743_R2
noncomputable section

def inc (F : ℕ → ℝ) (x : ℕ) : ℝ := F (2*x)-F x
def span (F : ℕ → ℝ) (j x : ℕ) : ℝ := (F (2^j*x)-F x)/inc F x
def series (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 1+q*series q j

def Regular (F : ℕ → ℝ) (q : ℝ) : Prop :=
  0 < q ∧ ∀ b : ℕ, 0 < b →
    Tendsto (fun n : ℕ => inc F (2*(b*10^n))/inc F (b*10^n)) atTop (𝓝 q)

variable {F : ℕ → ℝ} {q : ℝ}

theorem nonneg (mono : Monotone F) (x : ℕ) : 0 ≤ inc F x :=
  sub_nonneg.mpr (mono (by omega : x ≤ 2*x))

theorem eventually_pos (mono : Monotone F) (reg : Regular F q)
    (b : ℕ) (hb : 0 < b) : ∀ᶠ n : ℕ in atTop, 0 < inc F (b*10^n) := by
  filter_upwards [(reg.2 b hb).eventually (Ioi_mem_nhds reg.1)] with n hn
  change 0 < inc F (2*(b*10^n))/inc F (b*10^n) at hn
  by_contra! bad
  rw [le_antisymm bad (nonneg mono _),div_zero] at hn
  exact lt_irrefl _ hn

theorem span_step (F : ℕ → ℝ) (j x : ℕ) (hx : 0 < inc F x)
    (hy : 0 < inc F (2*x)) :
    span F (j+1) x = 1 + inc F (2*x)/inc F x * span F j (2*x) := by
  unfold span
  rw [show 2^(j+1)*x = 2^j*(2*x) by ring]
  field_simp
  unfold inc
  ring

theorem span_limit (mono : Monotone F) (reg : Regular F q) (j b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => span F j (b*10^n)) atTop (𝓝 (series q j)) := by
  induction j generalizing b with
  | zero => simp [span,series]
  | succ j ih =>
    have h : Tendsto (fun n : ℕ => span F j (2*(b*10^n))) atTop (𝓝 (series q j)) := by
      simpa only [Nat.mul_assoc 2 b] using ih (2*b) (by positivity)
    have l : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    rw [series]
    refine (l.add ((reg.2 b hb).mul h)).congr' ?_
    filter_upwards [eventually_pos mono reg b hb,eventually_pos mono reg (2*b) (by positivity)]
      with n a d
    rw [Nat.mul_assoc 2 b] at d
    exact (span_step F j (b*10^n) a d).symm

theorem series_lt (hq : 0 < q) (j : ℕ) : series q j < series q (j+1) := by
  induction j with
  | zero => simp [series]
  | succ j ih =>
    change 1 + q*series q j < 1 + q*series q (j+1)
    linarith only [mul_lt_mul_of_pos_left ih hq]

/-- An exact empty interval between 2x and 2y gives a bound on what
can be gained by moving it to a later dyadic scale. -/
theorem lift_bound (mono : Monotone F) {x y z j M : ℕ}
    (hx : 0 < inc F x) (hy : 0 < inc F y) (hz : 0 < inc F z)
    (zx : z ≤ x) (xy : x ≤ y) (xM : 2*x ≤ 2^M*z) (flat : F (2*y)=F (2*x)) :
    (F (2^(j+1)*y)-F (2^(j+1)*x))/inc F z ≤
      (span F (j+1) y - span F (j+1) x)*span F M z := by
  have eq (a : ℕ) (ha : 0 < inc F a) :
      (span F (j+1) a-1)*inc F a = F (2^(j+1)*a)-F (2*a) := by
    rw [sub_mul,span,div_mul_cancel₀ _ ha.ne',one_mul]
    unfold inc
    ring
  have sy : 0 ≤ span F (j+1) y-1 := by
    apply nonneg_of_mul_nonneg_left _ hy
    rw [eq y hy]
    exact sub_nonneg.mpr (mono (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)))
  have smaller : inc F y ≤ inc F x := by
    unfold inc
    rw [flat]
    exact sub_le_sub_left (mono xy) _
  have gap : F (2^(j+1)*y)-F (2^(j+1)*x) ≤
      (span F (j+1) y-span F (j+1) x)*inc F x := by
    have sub := mul_le_mul_of_nonneg_left smaller sy
    linarith only [eq x hx,eq y hy,flat,sub]
  have sign : 0 ≤ span F (j+1) y-span F (j+1) x :=
    nonneg_of_mul_nonneg_left ((sub_nonneg.mpr (mono (Nat.mul_le_mul_left _ xy))).trans gap) hx
  calc
    _ ≤ ((span F (j+1) y - span F (j+1) x)*inc F x)/inc F z :=
      div_le_div_of_nonneg_right gap hz.le
    _ = (span F (j+1) y - span F (j+1) x)*(inc F x/inc F z) := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub (mono xM) (mono zx)) hz.le) sign

theorem lift_limit (mono : Monotone F) (reg : Regular F q)
    {a b : ℕ} (ha : 0 < a) (ab : a ≤ b)
    (flat : ∀ n : ℕ, F (2*(b*10^n)) = F (2*(a*10^n))) (j : ℕ) :
    Tendsto (fun n : ℕ => (F (2^(j+1)*(b*10^n))-F (2^(j+1)*(a*10^n))) /
      inc F (10^n)) atTop (𝓝 0) := by
  have hb := ha.trans_le ab
  let M := 2*a
  have l := ((span_limit mono reg (j+1) b hb).sub
    (span_limit mono reg (j+1) a ha)).mul (span_limit mono reg M 1 (by decide))
  simp only [one_mul,sub_self,zero_mul] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (sub_nonneg.mpr
      (mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ab)))) (nonneg mono _)
  · have h1 := eventually_pos mono reg 1 (by decide)
    simp only [one_mul] at h1
    filter_upwards [h1,eventually_pos mono reg a ha,eventually_pos mono reg b hb] with n z x y
    have up : 2*(a*10^n) ≤ 2^M*10^n := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide : 1<2)).le
    exact lift_bound mono x y z (Nat.le_mul_of_pos_left _ ha)
      (Nat.mul_le_mul_right _ ab) up (flat n)

/-- Telescope the lifted intervals, replacing one factor of B by 2^u at
a time. The number of replacements is fixed before taking the limit. -/
theorem replace_limit (mono : Monotone F) (reg : Regular F q)
    {u B : ℕ} (hB : 2^u < B)
    (flat : ∀ i n : ℕ, F (2*(B^(i+1)*10^n)) = F (2*(2^u*B^i*10^n)))
    (r j : ℕ) :
    Tendsto (fun n : ℕ => (F (2^(j+1)*(B^r*10^n))-F (2^(j+1)*((2^u)^r*10^n))) /
      inc F (10^n)) atTop (𝓝 0) := by
  induction r generalizing j with
  | zero =>
    simpa only [pow_zero,sub_self,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  | succ r ih =>
    have pos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
    have ab : 2^u*B^r ≤ B^(r+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hB.le
    have a := lift_limit mono reg (by positivity : 0<2^u*B^r) ab (flat r) j
    have h := a.add (ih (j+u))
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [show 2^(j+u+1)*(B^r*10^n) = 2^(j+1)*(2^u*B^r*10^n) by ring,
      show 2^(j+u+1)*((2^u)^r*10^n) = 2^(j+1)*((2^u)^(r+1)*10^n) by ring]
    ring

/-- A whole geometric ladder of flat intervals is impossible even if
the limiting doubling ratio of the increments is much less than 2. -/
theorem no_ladder (mono : Monotone F) (reg : Regular F q)
    {u B : ℕ} (hB : 2^u < B)
    (flat : ∀ i n : ℕ, F (2*(B^(i+1)*10^n)) = F (2*(2^u*B^i*10^n))) : False := by
  obtain ⟨s,_,hs⟩ := crosses (by positivity) hB
  let r := s+1
  let j := u*r+1
  have lower := (span_limit mono reg (j+1) 1 (by decide)).sub
    (span_limit mono reg j 1 (by decide))
  simp only [one_mul] at lower
  have upper := replace_limit mono reg hB flat r 0
  have rel : series q (j+1)-series q j ≤ 0 := by
    apply le_of_tendsto_of_tendsto' lower upper
    intro n
    dsimp only [span]
    rw [←sub_div,sub_sub_sub_cancel_right]
    have a : 2^(j+1) ≤ 2*B^r := by
      have k : 2*(2^u)^r ≤ B^r := le_trans (Nat.mul_le_mul_right _ (by decide : 2≤10)) hs
      unfold j
      rw [pow_succ',pow_succ' 2 (u*r),pow_mul]
      exact Nat.mul_le_mul_left _ k
    have b : 2^j*10^n = 2^(0+1)*((2^u)^r*10^n) := by unfold j;ring
    rw [b]
    exact div_le_div_of_nonneg_right (sub_le_sub
      (mono ((Nat.mul_le_mul_right (10^n) a).trans_eq (Nat.mul_assoc _ _ _))) le_rfl) (nonneg mono _)
  exact (sub_pos.mpr (series_lt reg.1 j)).not_ge rel

theorem scaled (reg : Regular F q) (z : ℕ) (hz : 0 < z) :
    Regular (fun x => F (z*x)) q := by
  refine ⟨reg.1,?_⟩
  intro b hb
  have eq (x : ℕ) : inc (fun t => F (z*t)) x = inc F (z*x) := by
    change F (z*(2*x))-F (z*x) = F (2*(z*x))-F (z*x)
    rw [Nat.mul_left_comm z 2]
  simp only [eq,Nat.mul_left_comm z 2]
  simpa only [Nat.mul_assoc z b] using reg.2 (z*b) (by positivity)

/-- Every nonempty integer decimal interval at arbitrarily late scales
has a strict increase. Applies to any nondecreasing function. -/
theorem increases (mono : Monotone F) (reg : Regular F q)
    (p : ℕ) (hp : 0 < p) (E : ℕ) :
    ∃ k ≥ E, F (p*10^k) < F ((p+1)*10^k) := by
  by_contra! no
  obtain ⟨u,v,_,lt,near⟩ := powers_below p hp
  let B := 10^v
  let z := 5*(p+1)*10^E
  have hz : 0 < z := by unfold z;positivity
  have gm : Monotone (fun x => F (z*x)) := fun _ _ h => mono (Nat.mul_le_mul_left z h)
  apply no_ladder gm (scaled reg z hz) lt
  intro i n
  let k := E+1+v*i+n
  have hi : z*(2*(B^(i+1)*10^n)) = (p+1)*10^(v+k) := by
    unfold z B k
    rw [pow_succ' (10^v) i,pow_add 10 v,pow_add 10 (E+1+v*i),pow_add 10 (E+1),
      pow_succ 10 E,pow_mul]
    ring
  have lo : p*10^(v+k) ≤ z*(2*(2^u*B^i*10^n)) := by
    calc
      p*10^(v+k) = p*10^v*10^k := by rw [pow_add,Nat.mul_assoc]
      _ ≤ (p+1)*2^u*10^k := Nat.mul_le_mul_right _ near.le
      _ = z*(2*(2^u*B^i*10^n)) := by
        unfold z B k
        rw [pow_add 10 (E+1+v*i),pow_add 10 (E+1),pow_succ 10 E,pow_mul]
        ring
  apply le_antisymm
  · change F (z*(2*(B^(i+1)*10^n))) ≤ F _
    rw [hi]
    exact (no _ (by unfold k;omega)).trans (mono lo)
  · apply gm
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ lt.le

end
end Sum301.Annulus
