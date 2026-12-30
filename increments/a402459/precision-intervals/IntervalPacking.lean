import Valuation

/-! Interval separation for OEIS A402459. Liuning Peng with OpenAI Codex. -/

namespace OddPacking

/-- Only the odd length size window and a common 3-adic precision. -/
structure Band (n k y : ℕ) : Prop where
  base : 3 ≤ n
  precision : n ≤ k
  low : 5*(3^n)^2 ≤ 2*y^2+1
  high : y^2 < 3*(3^n)^2
  root : 3^k ∣ 2*y^2+1

theorem Band.bounds {n k y : ℕ} (h : Band n k y) :
    79*3^n<50*y ∧ 50*y<87*3^n := by
  have hp : 27≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h.base
  have hh := h.low
  have ht := h.high
  constructor
  · by_contra! he
    have := Nat.pow_le_pow_left he 2
    nlinarith
  · by_contra! he
    have := Nat.pow_le_pow_left he 2
    nlinarith

def Zone (H y : ℕ) : Prop :=
  0<y ∧ (450*y < 87*H ∨
    (79*H < 150*y ∧ 150*y < 87*H) ∨
    (79*H < 50*y ∧ 50*y < 87*H))

theorem Band.zone {n k y : ℕ} (h : Band n k y) : Zone (3^k) y := by
  have hk := h.precision
  have h1 := h.bounds
  have hp : 0<3^n := by positivity
  refine ⟨by omega,?_⟩
  rcases (show k=n ∨ k=n+1 ∨ n+2≤k by omega) with h0|h0|h0
  · rw [h0]
    exact .inr (.inr h1)
  · rw [h0,pow_succ]
    exact .inr (.inl (by omega))
  · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h0
    rw [pow_add] at this
    exact .inl (by omega)

theorem zone_rigid {H y z : ℕ} (hy : Zone H y) (hz : Zone H z)
    (hle : z≤y) (hd : H∣y-z ∨ H∣y+z) : y=z := by
  unfold Zone at hy hz
  rcases hd with ⟨c,hc⟩|⟨c,hc⟩
  · rcases (show c=0 ∨ c=1 ∨ 2≤c by omega) with hh|hh|hh
    · rw [hh,mul_zero] at hc;omega
    · rw [hh,mul_one] at hc;omega
    · have := Nat.mul_le_mul_left H hh
      omega
  · rcases (show c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ 4≤c by omega) with hh|hh|hh|hh|hh
    · rw [hh,mul_zero] at hc;omega
    · rw [hh,mul_one] at hc;omega
    · rw [hh] at hc;omega
    · rw [hh] at hc;omega
    · have := Nat.mul_le_mul_left H hh
      omega

theorem root_sign {k y z : ℕ} (hk : 0<k)
    (hy0 : 3^k∣2*y^2+1) (hz0 : 3^k∣2*z^2+1) (hl : z≤y) :
    3^k∣y-z ∨ 3^k∣y+z := by
  have hc := dvd_pow_self 3 (hk.ne' : k≠0)
  have hy : ¬3∣y := by
    intro hh
    have := dvd_pow hh (by decide : 2≠0)
    have := hc.trans hy0
    omega
  have hd := Nat.dvd_sub hy0 hz0
  have ht : 2*y^2+1-(2*z^2+1)=2*((y-z)*(y+z)) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [ht] at hd
  have he := ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬3∣2)).pow_left _).dvd_of_dvd_mul_left hd
  by_cases hh : 3∣y+z
  · have ht : ¬3∣y-z := by omega
    exact .inr (((Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left _).dvd_of_dvd_mul_left he)
  · exact .inl (((Nat.prime_three.coprime_iff_not_dvd.mpr hh).pow_left _).dvd_of_dvd_mul_right he)

theorem same {n b k y z : ℕ} (h : Band n k y) (g : Band b k z) (hl : z≤y) : y=z := by
  have hk := h.precision
  have hn := h.base
  exact zone_rigid h.zone g.zone hl (root_sign (by omega) h.root g.root hl)

theorem disjoint {n b k y z : ℕ} (h : Band n k y) (g : Band b k z) :
    n=b ∧ y=z := by
  have hr : y=z := by
    rcases le_total z y with hl|hl
    · exact same h g hl
    · exact (same g h hl).symm
  have hu := h.bounds
  have hv := g.bounds
  refine ⟨?_,hr⟩
  by_contra! hne
  rcases lt_or_gt_of_ne hne with he|he
  · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) he
    rw [pow_succ] at this
    omega
  · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) he
    rw [pow_succ] at this
    omega

end OddPacking

namespace OddPacking

/-- e is zero for even length and one for odd length.
Neither the exact valuation nor trit legality is needed. -/
structure Window (n e v x y : ℕ) : Prop where
  base : 3≤n
  bit : e≤1
  eq : 2*y^2+1=2*x^2+3^(2*n+e)
  top : 3^(2*n+e-1)≤x^2
  size : y^2<3^(2*n+e)
  val : 3^(2*v)∣2*y^2+1

variable {n e v x y k b f w a z : ℕ}

theorem Window.odd (h : Window n 1 v x y) (hs : n≤k) (hk : k≤2*v) :
    Band n k y := by
  have h1 := h.eq
  have h2 := h.top
  have h3 := h.size
  rw [pow_succ' 3 (2*n),mul_comm 2 n,pow_mul 3 n 2] at h1 h3
  rw [Nat.add_sub_cancel,mul_comm 2 n,pow_mul 3 n 2] at h2
  exact ⟨h.base,hs,by omega,h3,(pow_dvd_pow _ hk).trans h.val⟩

theorem Window.height (h : Window n e v x y) : 0<y ∧ y<2*3^n ∧ (e=0 → y<3^n) := by
  have h1 := h.eq
  have h2 := h.top
  have h3 := h.size
  have he := h.bit
  have hh : 0<(3:ℕ)^(2*n+e-1) := by positivity
  have hy : 0<y := by by_contra! hn;rw [show y=0 by omega] at h1;omega
  refine ⟨hy,?_,?_⟩
  · have ht := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2*n+e≤2*n+1 by omega)
    rw [pow_succ' 3 (2*n),mul_comm 2 n,pow_mul 3 n 2] at ht
    rw [mul_comm 2 n] at h3
    by_contra! hr
    have := Nat.pow_le_pow_left hr 2
    nlinarith
  · intro he
    rw [he,add_zero,mul_comm 2 n,pow_mul] at h3
    by_contra! hr
    have := Nat.pow_le_pow_left hr 2
    omega

theorem Window.in_zone (h : Window n e v x y) (hs : n+2*(1-e)≤k) (hk : k≤2*v) :
    Zone (3^k) y := by
  rcases Nat.eq_zero_or_pos e with he|he
  · have hh := h.height
    have ht := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show n+2≤k by omega)
    rw [pow_add] at ht
    exact ⟨hh.1,.inl (by have := hh.2.2 he;omega)⟩
  have := h.bit
  have he1 : e=1 := by omega
  subst e
  exact (h.odd (by omega) hk).zone

def Inner (H y : ℕ) : Prop :=
  0<y ∧ (3*y<H ∨ (79*H<150*y ∧ 150*y<87*H))

theorem Window.inner (h : Window n e v x y) (hs : n<k) (hk : k≤2*v) :
    Inner (3^k) y := by
  have hh := h.height
  have ht := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hs
  rw [pow_succ] at ht
  refine ⟨hh.1,?_⟩
  have := h.bit
  rcases (by omega : e=0 ∨ e=1) with he|he
  · exact .inl (by have := hh.2.2 he;omega)
  subst e
  have hu := (h.odd hs.le hk).bounds
  rcases lt_or_eq_of_le (show n+1≤k by omega) with h0|h0
  · have hv := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show n+2≤k by omega)
    rw [pow_add] at hv
    exact .inl (by omega)
  · rw [←h0,pow_succ]
    exact .inr (by omega)

theorem inner_unique {H : ℕ} (hy : Inner H y) (hz : Inner H z)
    (hl : z≤y) (hd : H∣y-z ∨ H∣y+z) : y=z := by
  unfold Inner at hy hz
  rcases hd with hd|⟨c,hc⟩
  · have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · rcases (by omega : c=0 ∨ c=1 ∨ 2≤c) with h|h|h
    · rw [h,mul_zero] at hc;omega
    · rw [h,mul_one] at hc;omega
    · have := Nat.mul_le_mul_left H h
      omega

theorem Window.identify (h : Window n e v x y) (g : Window b f w a z) (hr : y=z) :
    n=b ∧ e=f ∧ x=a ∧ y=z := by
  subst z
  have he := h.eq
  have he' := g.eq
  have hh := h.size
  have hh' := g.size
  have hl : 2*n+e=2*b+f := by
    by_contra! hd
    rcases lt_or_gt_of_ne hd with h0|h0
    · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h0
      rw [pow_succ] at this
      omega
    · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h0
      rw [pow_succ] at this
      omega
  rw [hl] at he
  have := h.bit
  have := g.bit
  exact ⟨by omega,by omega,by nlinarith,rfl⟩

/-- Shared precision interval. For odd lengths include both endpoints. -/
theorem meet (h : Window n e v x y) (g : Window b f w a z)
    (ht : k≤2*v) (hu : k≤2*w)
    (hs : (n<k ∧ b<k) ∨ (n+2*(1-e)≤k ∧ b+2*(1-f)≤k)) :
    n=b ∧ e=f ∧ x=a ∧ y=z := by
  have := h.base
  have hk : 0<k := by omega
  have hr := (pow_dvd_pow 3 ht).trans h.val
  have hr' := (pow_dvd_pow 3 hu).trans g.val
  apply h.identify g
  rcases le_total z y with hl|hl
  · have hd := root_sign hk hr hr' hl
    rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact inner_unique (h.inner h1 ht) (g.inner h2 hu) hl hd
    · exact zone_rigid (h.in_zone h1 ht) (g.in_zone h2 hu) hl hd
  · have hd := root_sign hk hr' hr hl
    rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact (inner_unique (g.inner h2 hu) (h.inner h1 ht) hl hd).symm
    · exact (zone_rigid (g.in_zone h2 hu) (h.in_zone h1 ht) hl hd).symm

end OddPacking

namespace OddPacking

structure Row (M n v x y : ℕ) : Prop where
  band : Window n 1 v x y
  slope : n≤2*v
  unit : ¬3^(2*v+1)∣2*y^2+1
  above : 10001≤n
  small : n≤v+M
  cap : 29*v≤225*M+995

variable {M n v x y b w a z : ℕ}

theorem separate (h : Row M n v x y) (g : Row M b w a z)
    (hl : v<w) : 2*v<b := by
  by_contra! hb
  have he := meet (k:=2*v) h.band g.band le_rfl (by omega) (.inr (by have := h.slope;omega))
  apply h.unit
  rw [he.2.2.2]
  exact (pow_dvd_pow _ (by omega : 2*v+1≤2*w)).trans g.band.val

theorem gap (h : Row M n v x y) (g : Row M b w a z) (hl : v<w) :
    2*(v+1) ≤ w+1+M := by
  have := separate h g hl
  have := g.small
  omega

theorem row_unique (h : Row M n v x y) (g : Row M b v a z) :
    n=b ∧ x=a ∧ y=z := by
  have he := meet (k:=2*v) h.band g.band le_rfl le_rfl
    (.inr (by have := h.slope;have := g.slope;omega))
  exact ⟨he.1,he.2.2⟩

theorem small_unique (hm : M≤1856) (h : Row M n v x y) (g : Row M b w a z) :
    v=w ∧ n=b ∧ x=a ∧ y=z := by
  have he : v=w := by
    rcases lt_trichotomy v w with ht|ht|ht
    · have := gap h g ht
      have := g.cap
      have := h.above
      have := h.small
      omega
    · exact ht
    · have := gap g h ht
      have := h.cap
      have := g.above
      have := g.small
      omega
  subst w
  exact ⟨rfl,row_unique h g⟩

theorem count {N : ℕ} (ns vs xs ys : ℕ → ℕ)
    (h : ∀ i≤N, Row M (ns i) (vs i) (xs i) (ys i))
    (hi : ∀ i<N, vs i<vs (i+1)) :
    29*2^N*(10002-2*M) ≤ 196*M+1024 := by
  have hs : 2^N*(10002-2*M)+M≤vs N+1 ∨ 5001≤M := by
    by_cases hm : 5001≤M
    · exact .inr hm
    left
    induction N with
    | zero =>
      have hv := h 0 le_rfl
      have := hv.small
      have := hv.above
      simp only [pow_zero,one_mul]
      omega
    | succ N ih =>
      have hw := ih (fun i he => h i (by omega)) (fun i he => hi i (by omega))
      have hv := gap (h N (by omega)) (h (N+1) le_rfl) (hi N (by omega))
      rw [pow_succ',mul_assoc]
      omega
  have hh := (h N le_rfl).cap
  rw [mul_assoc]
  rcases hs with hs|hs
  · omega
  · rw [show 10002-2*M=0 by omega,mul_zero,mul_zero];omega

theorem fifteen (hm : M≤5000) {N : ℕ} (ns vs xs ys : ℕ → ℕ)
    (h : ∀ i≤N, Row M (ns i) (vs i) (xs i) (ys i))
    (hi : ∀ i<N, vs i<vs (i+1)) : N<15 := by
  have hb := count ns vs xs ys h hi
  by_contra! hn
  have hu : (2:ℕ)^15 ≤ 2^N := Nat.pow_le_pow_right (by decide) hn
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 29 hu) (by omega : 2≤10002-2*M)
  omega

end OddPacking

namespace OddPacking
open TailWindow

/-- The interval input follows from exactly the same arithmetic data as the
previous offset theorem. Exactness at the bottom is required for gap counting. -/
theorem window_row {n v x y M : ℕ} (h : Full v (2*n+1) x y)
    (hm : n-v≤M) : Row M n v x y := by
  obtain ⟨hn,_,_,_,hv,_⟩ := full_bounds h
  rw [show (2*n+1)/2=n by omega] at hn hv
  have hhi := h.1.upper
  have hl := h.1.lower
  have hr := lift_one h.1
  have hd : 3^(2*v)∣2*y^2+1 := by
    have hc := hr.of_dvd (pow_dvd_pow 3 (show 2*v≤2*v+1 by omega))
    exact Nat.modEq_zero_iff_dvd.mp (hc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ 2)))
  have hu : ¬3^(2*v+1)∣2*y^2+1 := by
    intro h0
    have h1 := Nat.modEq_zero_iff_dvd.mp (hr.symm.trans (Nat.modEq_zero_iff_dvd.mpr h0))
    have h2 := Nat.le_of_dvd (by positivity : 0<2*3^(2*v)) h1
    rw [pow_succ] at h2
    have : 0<3^(2*v) := by positivity
    omega
  exact ⟨⟨by omega,by decide,h.1.relation,h.1.top,h.1.size,hd⟩,by omega,hu,hn,by omega,by omega⟩

theorem single {n b v w x y a z : ℕ} (h : Full v (2*n+1) x y) (g : Full w (2*b+1) a z)
    (hm : n-v≤1856) (hm' : b-w≤1856) :
    v=w ∧ n=b ∧ x=a ∧ y=z :=
  small_unique le_rfl (window_row h hm) (window_row g hm')

theorem at_most_fifteen {N : ℕ} (ns vs xs ys : ℕ → ℕ)
    (h : ∀ i≤N, Full (vs i) (2*ns i+1) (xs i) (ys i))
    (hm : ∀ i≤N, ns i-vs i≤5000)
    (hi : ∀ i<N, vs i<vs (i+1)) : N<15 :=
  fifteen le_rfl ns vs xs ys (fun i he => window_row (h i he) (hm i he)) hi

end OddPacking

#print axioms OddPacking.Band
#print axioms OddPacking.Band.bounds
#print axioms OddPacking.Zone
#print axioms OddPacking.Band.zone
#print axioms OddPacking.zone_rigid
#print axioms OddPacking.root_sign
#print axioms OddPacking.same
#print axioms OddPacking.disjoint
#print axioms OddPacking.Window
#print axioms OddPacking.Window.odd
#print axioms OddPacking.Window.height
#print axioms OddPacking.Window.in_zone
#print axioms OddPacking.Inner
#print axioms OddPacking.Window.inner
#print axioms OddPacking.inner_unique
#print axioms OddPacking.Window.identify
#print axioms OddPacking.meet
#print axioms OddPacking.Row
#print axioms OddPacking.separate
#print axioms OddPacking.gap
#print axioms OddPacking.row_unique
#print axioms OddPacking.small_unique
#print axioms OddPacking.count
#print axioms OddPacking.fifteen
#print axioms OddPacking.window_row
#print axioms OddPacking.single
#print axioms OddPacking.at_most_fifteen
