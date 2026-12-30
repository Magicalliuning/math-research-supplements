import Mathlib.Tactic

/-! A dimension-free counting lemma for square-free commuting actions. -/
namespace E86Pivot
open Finset
noncomputable section

variable {X I : Type*} [Fintype X]

/-- g is an edge indicator. The last inequality is exactly exclusion of a full square. -/
structure Model (X I : Type*) where
  T : I → Equiv.Perm X
  commute : ∀ i j x, T i (T j x) = T j (T i x)
  g : I → X → ℝ
  bit : ∀ i x, g i x = 0 ∨ g i x = 1
  square : ∀ j i, i ≠ j → ∀ x, g i x + g i (T j x) + g j x + g j (T i x) ≤ 3
  h : I → X → ℝ
  range : ∀ j x, 0 ≤ h j x ∧ h j x ≤ 1
  own : ∀ j x, h j (T j x) = h j x

variable (D : Model X I)

def fixedBy (i : I) (w : X → ℝ) : Prop := ∀ x, w (D.T i x) = w x

def mass (w : X → ℝ) := ∑ x, w x

def avg (w f : X → ℝ) := ∑ x, w x * f x

def loss (i : I) (x : X) := D.h i x * (1 - D.g i x)

def pay (c : ℝ) (i : I) (x : X) := 2 * D.h i x - 1 - 2*c * loss D i x

def mask (j i : I) (x : X) := D.h j x * D.h j (D.T i x)

/-- A single dictionary for each pivot j. The active subset and coefficients can
vary with i. The functions need not have disjoint supports. -/
structure Library (M : ℕ) where
  pool : I → Finset (X → ℝ)
  size : ∀ j, (pool j).card ≤ M
  pos : ∀ j, ∀ u ∈ pool j, ∀ x, 0 ≤ u x
  parts : I → I → Finset (X → ℝ)
  sub : ∀ j i, i ≠ j → parts j i ⊆ pool j
  stable : ∀ j i, i ≠ j → ∀ u ∈ parts j i, fixedBy D i u
  coef : I → I → (X → ℝ) → ℝ
  good : ∀ j i, i ≠ j → ∀ u ∈ parts j i, 0 ≤ coef j i u
  cover : ∀ j i, i ≠ j → ∀ x, ∑ u ∈ parts j i, coef j i u * u x = 1 - mask D j i x

theorem shift (i : I) (w f : X → ℝ) (hi : fixedBy D i w) :
    (∑ x, w x * f (D.T i x)) = ∑ x, w x * f x := by
  unfold fixedBy at hi
  simpa only [hi] using Equiv.sum_comp (D.T i) (fun x => w x * f x)

omit [Fintype X] in
theorem pay_le (c : ℝ) (hc : 1 ≤ c) (i : I) (x : X) :
    pay D c i x ≤ 2 * D.g i x - 1 := by
  unfold pay loss
  rcases D.bit i x with h|h
  · rw [h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (D.range i x).1]
  · rw [h]
    linarith only [(D.range i x).2]

theorem separated (i j : I) (h : i ≠ j) (c : ℝ) (hc : 1 ≤ c)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hi : fixedBy D i w) (hj : fixedBy D j w) :
    avg w (pay D c i) + avg w (pay D c j) ≤ mass w := by
  have a := shift D i w (D.g j) hi
  have b := shift D j w (D.g i) hj
  have t := sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (D.square j i h x) (hw x))
  have u := sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (pay_le D c hc i x) (hw x))
  have v := sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (pay_le D c hc j x) (hw x))
  simp_rw [mul_add, sum_add_distrib, a, b, ← sum_mul] at t
  simp_rw [mul_sub, mul_left_comm (w _) 2, mul_one, sum_sub_distrib, ← mul_sum] at u v
  unfold avg mass
  linarith only [u,v,t]

theorem leakage (j i : I) (h : i ≠ j) (c : ℝ) (hc : 1 ≤ c)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hi : fixedBy D i w) (hj : fixedBy D j w) :
    (∑ x, w x * mask D j i x * pay D c i x) ≤ 2 * avg w (loss D j) := by
  have hfix : fixedBy D j (fun x => w x * mask D j i x) := by
    intro x
    simp only [mask, hj x, D.own, D.commute i j]
  have step (x : X) :
      w x * mask D j i x * pay D c i x + w x * mask D j i x * pay D c i (D.T j x) ≤
        2 * (w x * loss D j x + w x * loss D j (D.T i x)) := by
    have hp : 0 ≤ mask D j i x := mul_nonneg (D.range j x).1 (D.range j _).1
    have ht : pay D c i x + pay D c i (D.T j x) ≤
        2 * ((1-D.g j x)+(1-D.g j (D.T i x))) := by
      linarith only [D.square j i h x, pay_le D c hc i x, pay_le D c hc i (D.T j x)]
    have h1 (z : X) : 0 ≤ 1-D.g j z := by rcases D.bit j z with b|b <;> rw [b] <;> norm_num
    have m1 : mask D j i x ≤ D.h j x :=
      mul_le_of_le_one_right (D.range j x).1 (D.range j _).2
    have m2 : mask D j i x ≤ D.h j (D.T i x) :=
      mul_le_of_le_one_left (D.range j _).1 (D.range j x).2
    rw [← mul_add]
    apply le_trans (mul_le_mul_of_nonneg_left ht (mul_nonneg (hw x) hp))
    unfold loss
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m1 (h1 x)) (hw x),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m2 (h1 (D.T i x))) (hw x)]
  have ht := sum_le_sum (s := univ) (fun x _ => step x)
  rw [sum_add_distrib, shift D j _ _ hfix, ← mul_sum, sum_add_distrib, shift D i _ _ hi] at ht
  unfold avg
  linarith only [ht]

theorem consume (j i : I) (c : ℝ)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hi : fixedBy D i w) :
    avg w (pay D c j) + 2*c * avg w (loss D j) ≤ avg w (mask D j i) := by
  have t := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left
    (show D.h j x + D.h j (D.T i x) - 1 ≤ mask D j i x by
      unfold mask
      nlinarith only [mul_nonneg (sub_nonneg.mpr (D.range j x).2)
        (sub_nonneg.mpr (D.range j (D.T i x)).2)]) (hw x))
  simp_rw [mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib, shift D i w (D.h j) hi] at t
  unfold avg pay
  simp_rw [mul_sub, mul_one, mul_left_comm (w _) 2, mul_left_comm (w _) (2*c),
    sum_sub_distrib, ← mul_sum]
  linarith only [t]

variable {M : ℕ}

theorem grow (B : Library D M) (j i : I) (h : i ≠ j)
    (a c : ℝ) (ha : 1 ≤ a) (hc : a ≤ c)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hi : fixedBy D i w) (hj : fixedBy D j w)
    (pi : mass w < (a+1)*avg w (pay D c i)) (pj : mass w < (a+1)*avg w (pay D c j)) :
    ∃ u ∈ B.pool j, fixedBy D i u ∧
      mass (fun x => w x*u x) < a * avg (fun x => w x*u x) (pay D c i) := by
  have ha' : 0 ≤ a := by linarith
  have hp : 0 < a+1 := by linarith
  have loss_pos : 0 ≤ avg w (loss D j) := by
    apply sum_nonneg
    intro x _
    apply mul_nonneg (hw x)
    apply mul_nonneg (D.range j x).1
    rcases D.bit j x with b|b <;> rw [b] <;> norm_num
  have p1 := consume D j i c w hw hi
  have p2 := leakage D j i h c (ha.trans hc) w hw hi hj
  have p3 : mass w < avg w (pay D c j) + a*avg w (pay D c i) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [pj, mul_lt_mul_of_pos_left pi (show 0 < a by linarith)]
  have pos : 0 < ∑ x, w x * (1 - mask D j i x) * (a * pay D c i x - 1) := by
    have expand (x : X) : w x * (1 - mask D j i x) * (a*pay D c i x - 1) =
        a * (w x * pay D c i x) - a*(w x*mask D j i x*pay D c i x) -
        w x + w x * mask D j i x := by ring
    simp_rw [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    unfold mass at p3
    unfold avg at p1 p3 p2 loss_pos
    linarith only [p1,p3,mul_le_mul_of_nonneg_left p2 ha',
      mul_le_mul_of_nonneg_right hc loss_pos]
  have identity : (∑ x, w x * (1-mask D j i x)*(a*pay D c i x-1)) =
      ∑ u ∈ B.parts j i, B.coef j i u *
        (a*avg (fun x => w x*u x) (pay D c i) - mass (fun x => w x*u x)) := by
    simp_rw [← B.cover j i h, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro u _
    unfold avg mass
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rw [identity] at pos
  by_contra no
  apply (not_le.mpr pos)
  apply sum_nonpos
  intro u hu
  apply mul_nonpos_of_nonneg_of_nonpos (B.good j i h u hu)
  apply sub_nonpos.mpr
  exact le_of_not_gt fun hgt => no ⟨u,B.sub j i h hu,B.stable j i h u hu,hgt⟩

def cap (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + M * cap M n

/-- The uniform cardinal bound. n counts remaining refinements, not cube dimension. -/
theorem count (B : Library D M) (c : ℝ) (n : ℕ) (hc : (n : ℝ)+1 ≤ c)
    (s : Finset I) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hi : ∀ i ∈ s, fixedBy D i w)
    (ps : ∀ i ∈ s, mass w < ((n : ℝ)+2)*avg w (pay D c i)) :
    s.card ≤ cap M n := by
  classical
  induction n generalizing s w with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hc ps
    rw [cap, card_le_one]
    intro i h₁ j h₂
    by_contra h
    linarith only [ps i h₁, ps j h₂, separated D i j h c hc w hw (hi i h₁) (hi j h₂)]
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with he|⟨j,hj⟩
    · simp [he]
    let J (u : X → ℝ) := (s.erase j).filter (fun i => fixedBy D i u ∧
      mass (fun x => w x*u x) < ((n : ℝ)+2)*avg (fun x => w x*u x) (pay D c i))
    have hc' : (n : ℝ)+2 ≤ c := by push_cast at hc; linarith
    have bound : ∀ u ∈ B.pool j, (J u).card ≤ cap M n := by
      intro u hu
      apply ih (by linarith) (J u) (fun x => w x*u x) (fun x => mul_nonneg (hw x) (B.pos j u hu x))
      · intro i h x
        obtain ⟨hs,hiu,_⟩ := mem_filter.mp h
        exact congrArg₂ (· * ·) (hi i (mem_of_mem_erase hs) x) (hiu x)
      · intro i h
        exact (mem_filter.mp h).2.2
    have sub : s.erase j ⊆ (B.pool j).biUnion J := by
      intro i h
      obtain ⟨ne,his⟩ := mem_erase.mp h
      have pc (l : I) (hl : l ∈ s) :
          mass w < ((n : ℝ)+2+1)*avg w (pay D c l) := by
        have t := ps l hl
        push_cast at t
        linarith only [t]
      obtain ⟨u,hu,hfix,hgt⟩ := grow D B j i ne ((n : ℝ)+2) c (by linarith [Nat.cast_nonneg (α := ℝ) n]) hc'
        w hw (hi i his) (hi j hj) (pc i his) (pc j hj)
      exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨h,hfix,hgt⟩⟩
    have hcap : (s.erase j).card ≤ M*cap M n := by
      calc
        _ ≤ ((B.pool j).biUnion J).card := card_le_card sub
        _ ≤ ∑ u ∈ B.pool j, (J u).card := card_biUnion_le
        _ ≤ ∑ _u ∈ B.pool j, cap M n := sum_le_sum bound
        _ = (B.pool j).card * cap M n := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (B.size j)
    rw [cap]
    have eq := card_erase_add_one hj
    omega

/-- A dictionary of whole complementary masks. For involutions the mask indexed
by i is fixed by i. Thus a bound on the number of distinct translations suffices. -/
def whole (inv : ∀ i x, D.T i (D.T i x) = x)
    (P : I → Finset (X → ℝ))
    (small : ∀ j, (P j).card ≤ M)
    (ok : ∀ j, ∀ u ∈ P j, ∀ x, 0 ≤ u x)
    (has : ∀ j i, i ≠ j → (fun x => 1 - mask D j i x) ∈ P j) :
    Library D M where
  pool := P
  size := small
  pos := ok
  parts := fun j i => {fun x => 1-mask D j i x}
  sub := by
    intro j i hij u hu
    rw [mem_singleton.mp hu]
    exact has j i hij
  stable := by
    intro j i _ u hu x
    rw [mem_singleton.mp hu]
    simp only [mask, inv, mul_comm]
  coef := fun _ _ _ => 1
  good := by intros; norm_num
  cover := by intros; simp

/-- The key pointwise estimate for the Fourier consequence. -/
theorem posterior (a b c : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) (c0 : 0 ≤ c) :
    c*(a+b-1) ≤ a*(1-a) + b*(1-b) + max 0 (a+b-2+c) := by
  rcases le_total (a+b) 1 with h|h
  · linarith only [mul_nonpos_of_nonneg_of_nonpos c0 (by linarith : a+b-1 ≤ 0),
      mul_nonneg a0 (sub_nonneg.mpr a1), mul_nonneg b0 (sub_nonneg.mpr b1),
      le_max_left (0:ℝ) (a+b-2+c)]
  · have z := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1)
    rcases le_total (a+b-2+c) 0 with hc|hc
    · linarith only [z,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hc,
        le_max_left (0:ℝ) (a+b-2+c)]
    · linarith only [z,mul_nonneg ((show 0 ≤ 2-(a+b) by linarith)) hc,
        le_max_right (0:ℝ) (a+b-2+c)]

/-- Optimal accounting for weighted least squares. b_i,b_j are signed masses on
the current measure. E_i,E_j are unnormalised errors. -/
theorem energy_step (t m bi bj ei ej used removed child : ℝ)
    (ht : 2 ≤ t) (minerr : ej ≤ ei)
    (hi : m + (t*(t+1)-2)*ei < (t+1)*bi)
    (hj : m + (t*(t+1)-2)*ej < (t+1)*bj)
    (payMask : bj ≤ used) (spill : removed ≤ 2*ej)
    (refine : child ≤ ei) :
    (m-used) + ((t-1)*t-2)*child < t*(bi-removed) := by
  have ha : 0 ≤ (t-1)*t-2 := by nlinarith
  have hc : 0 ≤ t*(t+1)+2 := by nlinarith
  have hp : 0 < t := by linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ t+1 by linarith)
  linarith only [mul_lt_mul_of_pos_left hi hp, hj,
    mul_le_mul_of_nonneg_left minerr hc,
    mul_le_mul_of_nonneg_left payMask (show 0 ≤ t+1 by linarith),
    mul_le_mul_of_nonneg_left spill (show 0 ≤ t*(t+1) by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left refine ha)
      (show 0 ≤ t+1 by linarith)]

theorem least_squares (m a z : ℝ) (hm : 0 ≤ m) :
    m*(a-a^2) ≤ m*(a*(1-z)^2 + (1-a)*z^2) := by
  linarith only [mul_nonneg hm (sq_nonneg (a-z))]

/-- Positive coefficients split the complementary mass. -/
theorem pick_child {α : Type*} (s : Finset α) (coeff b m e : α → ℝ)
    (t : ℝ) (hp : ∀ i ∈ s, 0 ≤ coeff i)
    (h : (∑ i ∈ s, coeff i*m i) + ((t-1)*t-2)*(∑ i ∈ s, coeff i*e i) <
      t*(∑ i ∈ s, coeff i*b i)) :
    ∃ i ∈ s, m i + ((t-1)*t-2)*e i < t*b i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib] at h
  obtain ⟨i,hi,lt⟩ := exists_lt_of_sum_lt h
  refine ⟨i,hi,?_⟩
  by_contra! bad
  linarith only [lt, mul_le_mul_of_nonneg_left bad (hp i hi)]

/-- Finite gluing bound. The two plus-square contributions use the same edge
but independent random faces conditional on the edge. -/
theorem glue {α : Type*} [Fintype α] (q f w l : α → ℝ) (b d : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (sign : ∀ i, (f i)^2 ≤ 1)
    (covered : b ≤ ∑ i, q i*f i*l i)
    (face : (∑ i, q i*f i*w i) ≤ d)
    (pos : d ≤ b) :
    (b-d)^2 ≤ ∑ i, q i * (l i-w i)^2 := by
  have h (i : α) : 2*(b-d)*(q i*f i*l i - q i*f i*w i) ≤
      q i*(l i-w i)^2 + q i*(b-d)^2 := by
    linarith only [mul_nonneg (hq i) (sq_nonneg (l i-w i-(b-d)*f i)),
      mul_le_mul_of_nonneg_left (sign i) (mul_nonneg (hq i) (sq_nonneg (b-d)))]
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, hq1] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left (sub_le_sub covered face) (sub_nonneg.mpr pos)]

theorem glued_variance (l w : ℝ) (hl : l*l=l) (support : l*w=w) :
    (l-w)^2 = w^2-2*w+l := by linarith only [hl,support]

theorem entropy_obstruction (b u v d err : ℝ)
    (hb : 0 < b) (hu : 0 < u) (hv : v ≤ 1-u)
    (he : err ≤ b*u/3) (hd : d ≤ b+b*u/3) (hq : 0 ≤ v) :
    d*v+err < b := by
  have h1 := mul_le_mul_of_nonneg_right hd hq
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ b+b*u/3 by positivity)
  linarith only [h1,h2,he,mul_pos hb hu,mul_nonneg hb.le (sq_nonneg u)]

/-- Whole-mask special case, with independent per-row bounds on the number
of different single-coordinate translations. -/
theorem finite_translates (inv : ∀ i x, D.T i (D.T i x) = x)
    (P : I → Finset (X → ℝ)) (bound : ∀ j, (P j).card ≤ M)
    (occurs : ∀ j, ∀ u ∈ P j, ∃ i, ∀ x, u x = D.h j (D.T i x))
    (covers : ∀ j i, i ≠ j → (fun x => D.h j (D.T i x)) ∈ P j)
    (n : ℕ) (s : Finset I)
    (biased : ∀ i ∈ s, mass (fun _ : X => (1:ℝ)) <
      ((n:ℝ)+2) * avg (fun _ => 1) (pay D ((n:ℝ)+1) i)) :
    s.card ≤ cap M n := by
  classical
  let F (j : I) (u : X → ℝ) := fun x => 1 - D.h j x * u x
  let R (j : I) := (P j).image (F j)
  have size (j : I) : (R j).card ≤ M := card_image_le.trans (bound j)
  have pos (j : I) : ∀ v ∈ R j, ∀ x, 0 ≤ v x := by
    intro v hv x
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨i,h⟩ := occurs j u hu
    exact sub_nonneg.mpr ((mul_le_of_le_one_right (D.range j x).1
      (show u x ≤ 1 by rw [h x]; exact (D.range j _).2)).trans (D.range j x).2)
  have has (j i : I) (h : i ≠ j) : (fun x => 1 - mask D j i x) ∈ R j :=
    mem_image.mpr ⟨_, covers j i h, rfl⟩
  exact count D (whole D inv R size pos has) _ n (le_refl _) s
    (fun _ => 1) (by intro; norm_num) (by intros _ _ _; rfl) biased

/-- A constant signed bias forces a uniform lower bound on the escaping
mass at a suitably chosen integral depth. -/
theorem rounding (t b : ℝ) (ht : 0 ≤ t)
    (lo : 2 ≤ (t+1)*b) (hi : t*b ≤ 2) :
    (t*(t+1)-2)*b^2 ≤ 4*((t+1)*b-1) := by
  have h : ((t+1)*b-2)^2 ≤ b^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith only [h, mul_nonneg ht (sq_nonneg b),sq_nonneg b]

end
end E86Pivot

#print axioms E86Pivot.shift
#print axioms E86Pivot.pay_le
#print axioms E86Pivot.separated
#print axioms E86Pivot.leakage
#print axioms E86Pivot.consume
#print axioms E86Pivot.grow
#print axioms E86Pivot.count
#print axioms E86Pivot.posterior
#print axioms E86Pivot.energy_step
#print axioms E86Pivot.least_squares
#print axioms E86Pivot.pick_child
#print axioms E86Pivot.glue
#print axioms E86Pivot.glued_variance
#print axioms E86Pivot.entropy_obstruction
#print axioms E86Pivot.finite_translates
#print axioms E86Pivot.rounding
