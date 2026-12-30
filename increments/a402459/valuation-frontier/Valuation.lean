import Pade
import HenselCollapse10000

/-!
# High valuations in the ternary square-shift problem

Liuning Peng with OpenAI Codex. The specification of nextState is adapted
from the earlier HenselCollapse10000 development. The range and proof
dependencies are described in the accompanying README.
-/

/-! ## Unique -/

namespace TailWindow

/-- Full length, exact valuation and canonical leading trit. -/
structure High (v L x y : ℕ) : Prop where
  positive : 0<v
  lower : 2*v<L
  upper : L≤4*v+1
  unit : ∃ z : ℕ, x=3^v*z ∧ ¬3∣z
  relation : 2*y^2+1=2*x^2+3^L
  top : 3^(L-1)≤x^2
  size : y^2<3^L

theorem lift_one {v L x y : ℕ} (h : High v L x y) :
    2*y^2+1 ≡ 2*3^(2*v) [MOD 3^(2*v+1)] := by
  obtain ⟨z,hx,hz⟩ := h.unit
  have hu : z^2 ≡ 1 [MOD 3] := by
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases (show z%3=1 ∨ z%3=2 by omega) with he|he <;> rw [he]
  rw [h.relation,hx,mul_pow,←pow_mul,mul_comm v 2]
  have hh := (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 h.lower))
  have ht := Nat.ModEq.mul_left' (3^(2*v)) hu
  rw [mul_one,←pow_succ] at ht
  simpa only [add_zero] using (ht.mul_left 2).add hh

theorem size_split {v L x y : ℕ} (h : High v L x y) :
    y<2*3^(2*v) ∧ (y<3^(2*v) ∨ 3*3^(2*v)<2*y) := by
  have hp := h.positive
  have hn : 3≤(3:ℕ)^(2*v) := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤2*v)
  have hv : (3:ℕ)^(4*v)=(3^(2*v))^2 := by rw [←pow_mul];congr 1;omega
  have hi := h.size
  rcases lt_or_eq_of_le h.upper with hl|hl
  · have ht := (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : L≤4*v))
    rw [hv] at ht
    have hh : y<3^(2*v) := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      omega
    exact ⟨by omega,.inl hh⟩
  · have he := h.relation
    have ht := h.top
    rw [hl,pow_succ 3 (4*v),hv] at he hi
    rw [hl,Nat.add_sub_cancel,hv] at ht
    constructor
    · by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      nlinarith
    · right
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      nlinarith

theorem factor_residue {v y b : ℕ} (hp : 0<v)
    (h : 2*y^2+1 ≡ 2*3^(2*v) [MOD 3^(2*v+1)])
    (g : 2*b^2+1 ≡ 2*3^(2*v) [MOD 3^(2*v+1)]) (hle : b≤y) :
    3^(2*v+1)∣y-b ∨ 3^(2*v+1)∣y+b := by
  have h1 := g.trans h.symm
  have hi := Nat.pow_le_pow_left hle 2
  have hd := (Nat.modEq_iff_dvd' (by omega : 2*b^2+1≤2*y^2+1)).mp h1
  have ht : 2*y^2+1-(2*b^2+1)=2*((y-b)*(y+b)) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [ht] at hd
  have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬3∣2)).pow_left _).dvd_of_dvd_mul_left hd
  have hn : ¬3∣y := by
    intro hh
    have := dvd_pow hh (by decide : 2≠0)
    have hz := h.of_dvd (dvd_pow_self 3 (by omega : 2*v+1≠0))
    have h3 : 3 ∣ 2*3^(2*v) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    have he := Nat.modEq_zero_iff_dvd.mp (hz.trans (Nat.modEq_zero_iff_dvd.mpr h3))
    omega
  by_cases ha : 3∣y+b
  · have ht : ¬3∣y-b := by omega
    exact .inr (((Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left _).dvd_of_dvd_mul_left hc)
  · exact .inl (((Nat.prime_three.coprime_iff_not_dvd.mpr ha).pow_left _).dvd_of_dvd_mul_right hc)


theorem rigid_root {v L x y K a b : ℕ} (h : High v L x y) (g : High v K a b) (hle : b≤y) :
    y=b := by
  have ho := size_split h
  have ho' := size_split g
  have h0 : 0<3^(2*v) := by positivity
  rcases factor_residue h.positive (lift_one h) (lift_one g) hle with hd|hd
  · by_contra! he
    have hh := Nat.le_of_dvd (by omega : 0<y-b) hd
    rw [pow_succ] at hh
    omega
  · obtain ⟨k,hk⟩ := hd
    rw [pow_succ] at hk
    rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with h0|h1|h2
    · rw [h0,mul_zero] at hk
      omega
    · rw [h1,mul_one] at hk
      omega
    · have := Nat.mul_le_mul_left (3^(2*v)*3) h2
      omega

/-- One exact valuation, at most one window, even across length parities. -/
theorem unique {v L x y K a b : ℕ} (h : High v L x y) (g : High v K a b) :
    L=K ∧ x=a ∧ y=b := by
  have hr : y=b := by
    rcases le_total b y with hle|hle
    · exact rigid_root h g hle
    · exact (rigid_root g h hle).symm
  subst b
  have he := h.relation
  have hf := g.relation
  have hs := h.size
  have hg := g.size
  have hL : L=K := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with hl|hl
    · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl
      rw [pow_succ] at this
      omega
    · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl
      rw [pow_succ] at this
      omega
  subst K
  have hx : x=a := by nlinarith
  exact ⟨rfl,hx,rfl⟩

end TailWindow

/-! ## Recover -/

namespace TailWindow
open A402459.HenselCollapse10000

-- Reuse the earlier lift with its exact quotient.
private theorem nextState_spec {P y0 q : Nat} (h3P : 3 ∣ P)
    (hlt : y0 < P) (hmod3 : y0 % 3 = 1) (heq : 2 * y0 * y0 + 1 = P * q) :
    let st := nextState P y0 q
    st.1 < 3 * P ∧ st.1 % 3 = 1 ∧ 2 * st.1 * st.1 + 1 = (3 * P) * st.2 := by
  have ⟨m, hm⟩ := h3P
  have hP3 : P % 3 = 0 := by omega
  have hq3_lt : q % 3 < 3 := Nat.mod_lt q (by decide)
  unfold nextState
  match hqm : q % 3 with
  | 0 =>
    simp only
    refine ⟨by omega, hmod3, ?_⟩
    have hq3 : 3 * (q / 3) = q := by omega
    grind
  | 1 =>
    simp only
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm, show 2 * (3 * m) = 3 * (2 * m) by grind, Nat.add_mul_mod_self_left]
      exact hmod3
    · have hdiv3 : 3 * ((q + 8 * y0 + 8 * P) / 3) = q + 8 * y0 + 8 * P := by omega
      grind
  | 2 =>
    simp only
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm, Nat.add_mul_mod_self_left]
      exact hmod3
    · have hdiv3 : 3 * ((q + 4 * y0 + 2 * P) / 3) = q + 4 * y0 + 2 * P := by omega
      grind
  | _ + 3 => omega

def state : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => let p := state k
           nextState (3^(k+1)) p.1 p.2

theorem invariant (k : ℕ) :
    (state k).1<3^(k+1) ∧ (state k).1%3=1 ∧
      2*(state k).1*(state k).1+1=3^(k+1)*(state k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := nextState_spec (dvd_pow_self 3 (by omega : k+1≠0)) ih.1 ih.2.1 ih.2.2
    rw [pow_succ' 3 (k+1),state]
    exact h

def smallRoot (v : ℕ) : ℕ :=
  ((state (2*v)).1+2*3^(2*v))%3^(2*v+1)

def recover (v : ℕ) : ℕ :=
  let a := smallRoot v
  let b := 3^(2*v+1)-a
  if min a b < 3^(2*v) then min a b else max a b

theorem moved {v : ℕ} (hv : 0<v) :
    2*(smallRoot v)^2+1 ≡ 2*3^(2*v) [MOD 3^(2*v+1)] := by
  let r := (state (2*v)).1
  let Q := (3:ℕ)^(2*v)
  have hr : r%3=1 := (invariant (2*v)).2.1
  have h3 : 3∣Q := dvd_pow_self 3 (by omega)
  have hq : 3∣8*r+8*Q-2 := by omega
  have ha : 2*r^2+1=3^(2*v+1)*(state (2*v)).2 := by
    rw [sq,←mul_assoc];exact (invariant (2*v)).2.2
  have hm : smallRoot v ≡ r+2*Q [MOD 3^(2*v+1)] := Nat.mod_mod _ _
  have hs := ((hm.pow 2).mul_left 2).add_right 1
  apply hs.trans
  have h0 : 2≤8*r+8*Q := by omega
  have h1 : 2*(r+2*Q)^2+1 =
      2*Q+(2*r^2+1+Q*(8*r+8*Q-2)) := by
    linarith only [congrArg (fun z => Q*z) (Nat.sub_add_cancel h0)]
  rw [h1]
  have hd : 3^(2*v+1)∣2*r^2+1+Q*(8*r+8*Q-2) := by
    apply dvd_add
    · exact ⟨_,ha⟩
    · rw [pow_succ]
      exact mul_dvd_mul (dvd_refl Q) hq
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left (2*Q)

theorem shifted_root {v L x y : ℕ} (h : High v L x y) : recover v=y := by
  have hv := h.positive
  have hh := moved hv
  have hs := lift_one h
  have ha : smallRoot v<3^(2*v+1) := Nat.mod_lt _ (by positivity)
  have hb := size_split h
  have eq : y=smallRoot v ∨ y+smallRoot v=3^(2*v+1) := by
    have aux {z w : ℕ} (hz : z<3^(2*v+1)) (hw : w<3^(2*v+1))
        (hl : w≤z) (h0 : 3^(2*v+1)∣z-w ∨ 3^(2*v+1)∣z+w) :
        z=w ∨ z+w=3^(2*v+1) := by
      rcases h0 with hd|⟨t,ht⟩
      · have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
      · rcases (show t=0 ∨ t=1 ∨ 2≤t by omega) with h0|h1|h2
        · rw [h0,mul_zero] at ht;omega
        · rw [h1,mul_one] at ht;omega
        · have := Nat.mul_le_mul_left (3^(2*v+1)) h2
          omega
    have hy : y<3^(2*v+1) := by rw [pow_succ];omega
    rcases le_total (smallRoot v) y with h1|h1
    · exact aux hy ha h1 (factor_residue hv hs hh h1)
    · have := aux ha hy h1 (factor_residue hv hh hs h1)
      omega
  unfold recover
  simp only
  rw [pow_succ] at eq ⊢
  split <;> omega

end TailWindow

/-! ## Quotient -/

namespace TailWindow

/-- Lift at precision 2v+1. Folding at the midpoint selects the only
possible y among the two signs. -/
def side (v : ℕ) : ℕ :=
  let Q := 3^(2*v)
  let r := (state (2*v)).1
  if 2*Q≤r ∧ 2*r≤5*Q then 4 else 1

def kernelAt (v : ℕ) : ℕ :=
  let s := state (2*v)
  let c := side v
  3*s.2 + 2*c^2*3^(2*v) - 4*c*s.1

theorem fold_value (v : ℕ) :
    let r := (state (2*v)).1
    let z := side v*3^(2*v)
    recover v + r = z ∨ recover v + z = r := by
  let Q := (3:ℕ)^(2*v)
  let r := (state (2*v)).1
  have hr : r<3*Q := by
    have := (invariant (2*v)).1
    rw [pow_succ'] at this
    exact this
  have hr1 : r%3=1 := (invariant (2*v)).2.1
  have hr0 : 0<r := by omega
  have hq : 0<Q := by unfold Q;positivity
  have ho : Q%2=1 := by unfold Q;rw [Nat.pow_mod];simp
  have ha : smallRoot v = if r<Q then r+2*Q else r-Q := by
    unfold smallRoot
    rw [pow_succ']
    change (r+2*Q)%(3*Q)=_
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show r+2*Q=r-Q+3*Q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : r-Q<3*Q)]
  change recover v+r=side v*Q ∨ recover v+side v*Q=r
  have hv : side v = if 2*Q≤r ∧ 2*r≤5*Q then 4 else 1 := rfl
  by_cases h : r<Q
  · rw [if_pos h] at ha
    rw [if_neg (by omega : ¬ (2*Q≤r ∧ 2*r≤5*Q))] at hv
    rw [hv,one_mul]
    unfold recover
    simp only [ha,pow_succ' 3 (2*v)]
    dsimp [Q,r] at *
    split <;> omega
  · rw [if_neg h] at ha
    by_cases hb : 2*Q≤r ∧ 2*r≤5*Q
    · rw [if_pos hb] at hv
      rw [hv]
      unfold recover
      simp only [ha,pow_succ' 3 (2*v)]
      dsimp [Q,r] at *
      split <;> omega
    · rw [if_neg hb] at hv
      rw [hv,one_mul]
      unfold recover
      simp only [ha,pow_succ' 3 (2*v)]
      dsimp [Q,r] at *
      split <;> omega

theorem kernel_eq (v : ℕ) :
    2*(recover v)^2+1=3^(2*v)*kernelAt v := by
  let Q := (3:ℕ)^(2*v)
  let c := side v
  let r := (state (2*v)).1
  let q := (state (2*v)).2
  have hr : 2*r^2+1=3*Q*q := by
    have hh := (invariant (2*v)).2.2
    rw [pow_succ'] at hh
    rw [sq,←mul_assoc]
    exact hh
  have hk : 2*(recover v)^2+1+Q*(4*c*r)=Q*(3*q+2*c^2*Q) := by
    have hv : recover v+r=c*Q ∨ recover v+c*Q=r := fold_value v
    zify at hr hv ⊢
    rcases hv with hh|hh
    · linear_combination hr + 2*((recover v:ℤ)-r+c*Q)*hh
    · linear_combination hr + 2*((recover v:ℤ)+r-c*Q)*hh
  change 2*(recover v)^2+1=Q*(3*q+2*c^2*Q-4*c*r)
  rw [Nat.mul_sub]
  omega

end TailWindow

/-! ## Frontier -/

namespace TailWindow

/-- Keep the floor before converting the height to a length. -/
theorem precision {L v y : ℕ}
    (hy : y^2 < 3^L) (hv : 3^(2*v) ∣ 2*y^2+1) (ht : 397 ≤ 2*v/5) :
    254*(2*v/5)<45*L+150 := by
  let t := 2*v/5
  have hh : 3^(5*t) ∣ 2*y^2+1 := (pow_dvd_pow 3 (show 5*t≤2*v by dsimp [t];omega)).trans hv
  have hc : |(1:ℤ)|^45 ≤ 3^(t-397) := by
    rw [abs_one,one_pow]
    exact one_le_pow₀ (by decide)
  have hh' : (3:ℤ)^(5*t) ∣ 2*(y:ℤ)^2+1^2 := by
    rw [one_pow]
    exact_mod_cast hh
  have he := ixa_norm ht (by decide : ¬(3:ℤ)∣1) hc hh'
  rw [abs_of_nonneg (Int.natCast_nonneg y)] at he
  have he' : (3:ℕ)^(127*t-75) < y^45 := by exact_mod_cast he
  have h1 := Nat.pow_lt_pow_left he' (by decide : 2≠0)
  have h2 := Nat.pow_lt_pow_left hy (by decide : 45≠0)
  rw [←pow_mul 3,←pow_mul y,mul_comm 45 2,pow_mul y] at h1
  rw [←pow_mul 3] at h2
  have h3 : (127*t-75)*2<L*45 := by
    by_contra! h
    exact (h1.trans h2).not_ge (Nat.pow_le_pow_right (by decide) h)
  unfold t at h3
  omega

/-- A termwise guard. There is no length cap in this implication. -/
theorem arithmetic {m v n L : ℕ}
    (hn : 10001≤n) (hL : L≤2*n+1) (hm : n=v+m)
    (hp : 397≤2*v/5 → 254*(2*v/5)<45*L+150) :
    1139 ≤ m ∧ 29*v≤225*m+995 := by
  by_cases hv : 397≤2*v/5
  · have he := hp hv
    have hb : 29*v≤225*m+995 := by omega
    refine ⟨?_,hb⟩
    by_contra! hf
    have hh : n=10001 := by omega
    have : 3545≤2*v/5 := by omega
    omega
  · omega

/-- A rectangular covering in (m,v) can always be cut to a finite
interval of width linear in m. -/
theorem frontier {L n v m y : ℕ}
    (hn : 10001≤n) (hL : L≤2*n+1) (hm : n=v+m)
    (hy : y^2<3^L) (hd : 3^(2*v)∣2*y^2+1) :
    1139 ≤ m ∧ 29*v≤225*m+995 ∧
    (397≤2*v/5 → 254*(2*v/5)<45*L+150) := by
  have hp := precision hy hd
  have hh := arithmetic hn hL hm hp
  exact ⟨hh.1,hh.2,hp⟩

end TailWindow

/-! ## Bounds -/

namespace TailWindow
open A402459.HenselCollapse10000

/-- This includes both canonical branches, and also allows x below the
canonical odd range provided x is positive. -/
structure Candidate (n m v L x y : ℕ) : Prop where
  base : 10 ≤ n
  split : n = v+m
  high : n ≤ 2*v
  length : L=2*n ∨ L=2*n+1
  allowed : 0<x
  evenTop : L=2*n → 3^(2*n-1)≤x^2
  source : ∀ i, x^2/3^i%3≤1
  target : y^2<3^L
  shift : 2*y^2+1=2*x^2+3^L
  factor : 3^v∣x

variable {n m v L x y : ℕ}

theorem Candidate.divides (h : Candidate n m v L x y) :
    3^(2*v)∣2*y^2+1 := by
  have hl := h.length
  have hm := h.split
  rw [h.shift]
  have ht : 3^(2*v)∣x^2 := by
    rw [mul_comm 2 v,pow_mul]
    exact pow_dvd_pow_of_dvd h.factor _
  exact dvd_add (dvd_mul_of_dvd_right ht _) (pow_dvd_pow _ (by omega))

theorem Candidate.beyond (h : Candidate n m v L x y) : 10001≤n := by
  have hn := h.base
  by_contra! hh
  have he := h.shift
  have hd := (pow_dvd_pow 3 h.high).trans h.divides
  have hi := h.target
  have hc := h.source
  have ht := h.evenTop
  rw [sq x,sq y,←mul_assoc,←mul_assoc] at he
  rw [sq y,←mul_assoc] at hd
  rw [sq y] at hi
  simp only [sq] at hc ht
  rcases h.length with hl|hl
  · rw [hl] at he hi
    exact no_even_hiV_le_10000 (by omega) (by omega) he (ht hl) hi hd hc
  · rw [hl] at he hi
    rcases le_or_gt (3^n) x with hx|hx
    · exact no_odd_hi_le_10000 hn (by omega) he hx hi hd hc
    · exact no_odd_lo_le_10000 hn (by omega) he h.allowed hx hd hc

/-- The exact Padé floor is retained. The coarser affine bound alone
would allow m = 1138 at n = 10001. -/
theorem Candidate.bounds (h : Candidate n m v L x y) :
    10001≤n ∧ 5001≤v ∧ 1139 ≤ m ∧ m≤v ∧
    29*v≤225*m+995 ∧ 254*(2*v/5)<45*L+150 := by
  have hn := h.beyond
  have hv := h.high
  have hs := h.split
  have hl := h.length
  obtain ⟨h1,h2,h3⟩ := frontier hn (by omega) hs h.target h.divides
  exact ⟨hn,by omega,h1,by omega,h2,h3 (by omega)⟩

/-- If a cutoff on offsets is requested, the search interval is linear.
The lower endpoint of the length is independent of the offset cutoff. -/
theorem Candidate.finite (h : Candidate n m v L x y) {M : ℕ} (hm : m≤M) :
    v≤(225*M+995)/29 ∧ 20002≤L ∧ L≤2*((254*M+995)/29)+1 := by
  obtain ⟨hn,_,_,_,hu,_⟩ := h.bounds
  have := h.split
  have := h.length
  omega

end TailWindow

/-! ## Branches -/

namespace TailWindow

/-- Any v with 3^v dividing the original root can be used for the bound.
Only the reconstruction statement needs the exact valuation. -/
theorem canonical {n L x y v : ℕ} (hn : 10≤n) (hl : L=2*n ∨ L=2*n+1)
    (hi : n≤2*v) (hx : 3^(L-1)≤x^2) (hy : y^2<3^L)
    (he : 2*y^2+1=2*x^2+3^L) (hd : 3^v∣x)
    (hw : ∀ i, x^2/3^i%3≤1) :
    Candidate n (n-v) v L x y := by
  have hpx : 0<x := by
    have h1 : 0<(3:ℕ)^(L-1) := by positivity
    by_contra! ht
    rw [show x=0 by omega] at hx
    omega
  have hv : v≤n := by
    by_contra! hh
    have h0 : L≤v*2 := by omega
    have h1 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h0
    rw [pow_mul] at h1
    have h2 := Nat.pow_le_pow_left (Nat.le_of_dvd hpx hd) 2
    omega
  exact ⟨hn,by omega,hi,hl,hpx,by intro h; rwa [←h],hw,hy,he,hd⟩

theorem shift_trit {X k i : ℕ} (h : ∀ j, X/3^j%3≤1) :
    (3^k*X)/3^i%3≤1 := by
  rcases le_or_gt k i with he|he
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add, ←Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left X (by positivity : 0<3^k)]
    exact h a
  · have hh : 3^i*3∣3^k*X := by
      rw [←pow_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ he) _
    rw [←Nat.mod_mul_right_div_self,Nat.mod_eq_zero_of_dvd hh]
    simp

theorem leading {X k : ℕ} (hx : X<3^k) (h : ∀ i, X/3^i%3≤1) :
    ∀ i, (3^k+X)/3^i%3≤1 := by
  intro i
  rcases le_or_gt k i with he|he
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add,←Nat.div_div_eq_div_mul,add_comm (3^k) X,
      Nat.add_div_right _ (by positivity : 0<3^k),Nat.div_eq_of_lt hx,zero_add]
    exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
  · have hh : 3^i*3∣3^k := by rw [←pow_succ];exact pow_dvd_pow _ he
    rw [←Nat.mod_mul_right_div_self,Nat.add_mod, Nat.mod_eq_zero_of_dvd hh,zero_add,
      Nat.mod_mod,Nat.mod_mul_right_div_self]
    exact h i

/-- Stripped odd branch. No parity condition on v or u, no restriction
modulo 4 or 27, and no hypothesis about the factors of the repunit. -/
theorem stripped {m v u y : ℕ} (hn : 10≤v+m) (hv : m≤v)
    (hb : 2*(u^2+2*3^m*u)<3^(2*m))
    (hd : ∀ i, (u^2+2*3^m*u)/3^i%3≤1)
    (he : 2*y^2+1=3^(2*v)*(2*(3^m+u)^2+3*3^(2*m))) :
    Candidate (v+m) m v (2*(v+m)+1) (3^v*(3^m+u)) y := by
  have hp : (3^m+u)^2=3^(2*m)+(u^2+2*3^m*u) := by
    rw [mul_comm 2 m,pow_mul];ring
  have hL : (3:ℕ)^(2*(v+m)+1)=3^(2*v)*(3*3^(2*m)) := by
    rw [pow_succ',mul_add 2 v m,pow_add];ring
  have hx : (3^v*(3^m+u))^2=3^(2*v)*(3^m+u)^2 := by
    rw [mul_pow,←pow_mul,mul_comm v 2]
  have he' : 2*y^2+1=2*(3^v*(3^m+u))^2+3^(2*(v+m)+1) := by
    rw [hx,hL,he];ring
  refine ⟨hn,rfl,by omega,.inr rfl,by positivity,by omega,?_,?_,he',dvd_mul_right _ _⟩
  · intro i
    rw [hx,hp]
    exact shift_trit (leading (by omega) hd)
  · rw [hL]
    rw [hp] at he
    linarith only [he,Nat.mul_lt_mul_of_pos_left hb (by positivity : 0<3^(2*v))]

/-- Match the unscaled identity in the merged R3.H1.R1.H2 statement. -/
theorem zero_remainder {n v u y : ℕ} (hn : 16≤n) (hlo : v+3≤n) (hhi : n≤2*v)
    (hb : 2*(u^2+2*3^(n-v)*u)<3^(2*(n-v)))
    (hd : ∀ i, (u^2+2*3^(n-v)*u)/3^i%3≤1)
    (he : 2*y^2+1=2*(3^n+3^v*u)^2+3*(3^n)^2) :
    1139≤n-v ∧ 29*v≤225*(n-v)+995 ∧ 10001≤n := by
  have h0 : (3:ℕ)^n=3^v*3^(n-v) := by rw [←pow_add,show v+(n-v)=n by omega]
  have h1 : 2*y^2+1=3^(2*v)*(2*(3^(n-v)+u)^2+3*3^(2*(n-v))) := by
    rw [he,h0,mul_comm 2 v,pow_mul,mul_comm 2 (n-v),pow_mul];ring
  have hh := stripped (by omega) (by omega) hb hd h1
  have := hh.bounds
  omega

end TailWindow

/-! ## Periodic -/

namespace TailWindow

def baseV (m : ℕ) := max m (10001-m)
def lastV (m : ℕ) := (225*m+995)/29

/-- Actual offsets from the least exponent allowed by the length window.
The number of periods charged is at most one, even for very small periods. -/
def span (m P : ℕ) := min P (lastV m+1-baseV m)

def coefficient (m u : ℕ) := 2*(3^m+u)^2+3*3^(2*m)

/-- q can depend on the offset inside the period. A composite modulus works. -/
def Obstruction (M P a : ℕ) : Prop :=
  ∃ q : ℕ, 1<q ∧ 9^P ≡ 1 [MOD q] ∧
    ∀ b : ℕ, b<q → ¬ (2*b^2+1 ≡ 9^a*M [MOD q])

theorem obstruct {M P a y k : ℕ} (h : Obstruction M P a)
    (he : 2*y^2+1=9^(a+P*k)*M) : False := by
  obtain ⟨q,hq,hp,hw⟩ := h
  have hr : y%q ≡ y [MOD q] := Nat.mod_mod _ _
  have hv : 9^(a+P*k) ≡ 9^a [MOD q] := by
    rw [pow_add, pow_mul]
    simpa using (hp.pow k).mul_left (9^a)
  apply hw (y%q) (Nat.mod_lt _ (by omega))
  have ht := ((hr.pow 2).mul_left 2).add_right 1
  rw [he] at ht
  exact ht.trans (hv.mul_right M)

theorem Candidate.interval {n m v L x y : ℕ} (h : Candidate n m v L x y) :
    baseV m≤v ∧ v≤lastV m := by
  obtain ⟨hn,_,_,hv,hb,_⟩ := h.bounds
  have := h.split
  unfold baseV lastV
  omega

/-- Each survivor for a shifted square defeats at least one tested class
for every positive period. Nothing is assumed about classes outside the span. -/
theorem missing_class {n m v L x y M : ℕ} (h : Candidate n m v L x y)
    (he : 2*y^2+1=3^(2*v)*M) (P : ℕ) (hp : 0<P) :
    ∃ j<span m P, ¬Obstruction M P (baseV m+j) := by
  obtain ⟨hl,hu⟩ := h.interval
  let j := (v-baseV m)%P
  have hj : j<span m P :=
    lt_min (Nat.mod_lt _ hp) (by have := Nat.mod_le (v-baseV m) P; unfold j;omega)
  refine ⟨j,hj,?_⟩
  intro ho
  apply obstruct (k:=(v-baseV m)/P) (y:=y) ho
  have hs := Nat.mod_add_div (v-baseV m) P
  have heq : baseV m+j+P*((v-baseV m)/P)=v := by unfold j;omega
  rw [heq,he,pow_mul 3 2 v]
  rfl

theorem odd_cover {m v u y P : ℕ} (hn : 10≤v+m) (hv : m≤v)
    (hb : 2*(u^2+2*3^m*u)<3^(2*m))
    (hd : ∀ i, (u^2+2*3^m*u)/3^i%3≤1)
    (he : 2*y^2+1=3^(2*v)*coefficient m u)
    (hp : 0<P)
    (cover : ∀ j<span m P, Obstruction (coefficient m u) P (baseV m+j)) : False := by
  obtain ⟨j,hj,ho⟩ := missing_class (stripped hn hv hb hd he) he P hp
  exact ho (cover j hj)

end TailWindow

/-! ## TwoRanges -/

namespace TailWindow

/-- All exponents, without the high-valuation assumption. The first
interval also keeps every n<10 not handled by the prior certificate. -/
theorem split_all {m v u y : ℕ}
    (hb : 2*(u^2+2*3^m*u)<3^(2*m))
    (hd : ∀ i, (u^2+2*3^m*u)/3^i%3≤1)
    (he : 2*y^2+1=3^(2*v)*coefficient m u) :
    29*v≤225*m+995 ∧
    (v < max m (10-m) ∨
     (1139 ≤ m ∧ baseV m≤v ∧ v≤lastV m ∧
      254*(2*v/5)<45*(2*(v+m)+1)+150)) := by
  by_cases hl : v < max m (10-m)
  · exact ⟨by omega,.inl hl⟩
  have h := stripped (by omega) (by omega) hb hd he
  obtain ⟨_,_,hm,_,hv,hf⟩ := h.bounds
  exact ⟨hv,.inr ⟨hm,h.interval.1,h.interval.2,hf⟩⟩

/-- This tests only offsets appearing in one of the two allowed ranges.
In the first range the period need not be the same as in the second. -/
theorem cover_all {m v u y R P : ℕ}
    (hb : 2*(u^2+2*3^m*u)<3^(2*m))
    (hd : ∀ i, (u^2+2*3^m*u)/3^i%3≤1)
    (he : 2*y^2+1=3^(2*v)*coefficient m u)
    (hr : 0<R) (hp : 0<P)
    (low : ∀ j < min R (max m (10-m)), Obstruction (coefficient m u) R j)
    (high : 1139 ≤ m → ∀ j<span m P, Obstruction (coefficient m u) P (baseV m+j)) :
    False := by
  rcases (split_all hb hd he).2 with h|h
  · have hj : v%R < min R (max m (10-m)) :=
      lt_min (Nat.mod_lt _ hr) ((Nat.mod_le v R).trans_lt h)
    apply obstruct (k:=v/R) (y:=y) (low _ hj)
    rw [Nat.mod_add_div,he,pow_mul 3 2 v]
    rfl
  have hl := h.2.1
  unfold baseV at hl
  exact odd_cover (by omega) (by omega) hb hd he hp (high h.1)

end TailWindow

/-! ## Test -/

namespace TailWindow

def lengthAt (v : ℕ) : ℕ := Nat.log 3 (2*(recover v)^2+1)
def rootAt (v : ℕ) : ℕ := Nat.sqrt ((2*(recover v)^2+1-3^(lengthAt v))/2)

theorem read_back {v L x y : ℕ} (h : High v L x y) :
    recover v=y ∧ lengthAt v=L ∧ rootAt v=x := by
  have hy := shifted_root h
  have hl : lengthAt v=L := by
    unfold lengthAt
    rw [hy]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · have := h.relation
      omega
    · rw [pow_succ 3 L]
      have := h.size
      omega
  refine ⟨hy,hl,?_⟩
  unfold rootAt
  rw [hl,hy,h.relation,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2),sq x]
  exact Nat.sqrt_eq x

def Allowed (L x : ℕ) : Prop := ∀ i : Fin L, x^2/3^i.val%3≤1

instance (L x : ℕ) : Decidable (Allowed L x) := by unfold Allowed;infer_instance

theorem every_digit {L x : ℕ} (h : Allowed L x) (hh : x^2<3^L) :
    ∀ i, x^2/3^i%3≤1 := by
  intro i
  by_cases hi : i<L
  · exact h ⟨i,hi⟩
  rw [Nat.div_eq_of_lt (hh.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))]
  decide

/-- One test per valuation, independent of the maximum searched offset.
Both length parities and the square at the shifted word are recovered. -/
def pass (v : ℕ) : Bool :=
  let L := lengthAt v
  let x := rootAt v
  let y := recover v
  decide (0<v ∧ 2*v<L ∧ L≤4*v+1 ∧ 10≤L/2 ∧
    3^v∣x ∧ ¬3^(v+1)∣x ∧ 2*y^2+1=2*x^2+3^L ∧
    3^(L-1)≤x^2 ∧ y^2<3^L ∧ Allowed L x)

def Full (v L x y : ℕ) : Prop :=
  High v L x y ∧ 10≤L/2 ∧ ∀ i, x^2/3^i%3≤1

theorem pass_iff (v : ℕ) :
    pass v=true ↔ Full v (lengthAt v) (rootAt v) (recover v) := by
  simp only [pass,decide_eq_true_eq]
  constructor
  · rintro ⟨hp,hl,hu,hn,⟨z,hz⟩,hu',he,ht,hs,ha⟩
    have h3 : ¬3∣z := by
      intro hd
      apply hu'
      rw [hz,pow_succ]
      exact mul_dvd_mul (dvd_refl _) hd
    exact ⟨⟨hp,hl,hu,⟨z,hz,h3⟩,he,ht,hs⟩,hn,every_digit ha (by omega)⟩
  · rintro ⟨h,hn,hh⟩
    obtain ⟨z,hz,h3⟩ := h.unit
    refine ⟨h.positive,h.lower,h.upper,hn,⟨z,hz⟩,?_,h.relation,h.top,h.size,fun i => hh i⟩
    rw [hz,pow_succ]
    exact fun he => h3 ((Nat.mul_dvd_mul_iff_left (by positivity : 0<3^v)).mp he)

theorem full_bounds {v L x y : ℕ} (h : Full v L x y) :
    10001≤L/2 ∧ 5001≤v ∧ 1139≤L/2-v ∧ L/2-v≤v ∧
    29*v≤225*(L/2-v)+995 ∧ 254*(2*v/5)<45*L+150 := by
  obtain ⟨ha,hn,hc⟩ := h
  obtain ⟨z,hz,_⟩ := ha.unit
  have := ha.upper
  exact (canonical hn (by omega) (by omega) ha.top ha.size ha.relation ⟨z,hz⟩ hc).bounds

/-- Exact finite decision for any offset interval [0,M]. -/
def scan (M : ℕ) : Bool :=
  (List.range ((225*M+995)/29+1)).any fun v =>
    decide (5001≤v) && (pass v && decide (lengthAt v/2-v≤M))

theorem scan_iff (M : ℕ) :
    scan M=true ↔ ∃ v L x y, Full v L x y ∧ L/2-v≤M := by
  simp only [scan,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨v,_,_,hv,hm⟩
    exact ⟨v,_,_,_,(pass_iff v).mp hv,hm⟩
  · rintro ⟨v,L,x,y,hf,hm⟩
    obtain ⟨_,hv,_,_,hb,_⟩ := full_bounds hf
    obtain ⟨hy,hl,hx⟩ := read_back hf.1
    refine ⟨v,by omega,hv,(pass_iff v).mpr ?_,by omega⟩
    rwa [hy,hl,hx]

end TailWindow

/-! ## Words -/

namespace TailWindow

/-- The low-first convention used by A402459. The lower length limit
is explicit because the prior Hensel certificate starts at n=10. -/
theorem of_word {w : List ℕ} {x y v : ℕ}
    (hn : 10≤w.length/2) (hh : w.length/2≤2*v) (hv : 0<v)
    (ht : w.getLast?=some 1) (hd : ∀ i∈w,i≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (hz : ∃ z, x=3^v*z ∧ ¬3∣z) : Full v w.length x y := by
  have top (u : List ℕ) (h : u.getLast?=some 1) :
      3^(u.length-1)≤Nat.ofDigits 3 u := by
    induction u with
    | nil => simp at h
    | cons a u ih =>
      cases u with
      | nil => simp at h; simp [h,Nat.ofDigits]
      | cons b u =>
        have hs := ih (by simpa using h)
        rw [List.length_cons,Nat.add_sub_cancel,List.length_cons,pow_succ',
          Nat.ofDigits_cons]
        rw [List.length_cons,Nat.add_sub_cancel] at hs
        omega
  have read (u : List ℕ) (h : ∀ i∈u,i≤1) :
      2*Nat.ofDigits 3 (u.map (·+1))+1=2*Nat.ofDigits 3 u+3^u.length ∧
      2*Nat.ofDigits 3 u<3^u.length ∧ ∀ i, Nat.ofDigits 3 u/3^i%3≤1 := by
    induction u with
    | nil => simp [Nat.ofDigits]
    | cons a u ih =>
      obtain ⟨he,hs,hc⟩ := ih (fun i hi => h i (by simp [hi]))
      have ha := h a (by simp)
      rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
      refine ⟨by omega,by omega,?_⟩
      intro i
      cases i with
      | zero => rw [pow_zero,Nat.div_one];omega
      | succ i =>
        rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
          Nat.div_eq_of_lt (by omega : a<3),zero_add]
        exact hc i
  have ha := top w ht
  have hs := read w hd
  rw [hx] at ha
  rw [hx,hy] at hs
  obtain ⟨he,hb,hc⟩ := hs
  have hl : 2*v<w.length := by
    obtain ⟨z,hz,_⟩ := hz
    have hpos : 0<x := by
      have : 0<(3:ℕ)^(w.length-1) := by positivity
      by_contra! h
      rw [show x=0 by omega] at ha
      omega
    have hv' := Nat.pow_le_pow_left (Nat.le_of_dvd hpos (show 3^v∣x from ⟨z,hz⟩)) 2
    rw [←pow_mul,mul_comm v 2] at hv'
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h
    omega
  exact ⟨⟨hv,hl,by omega,hz,he,ha,by omega⟩,hn,hc⟩

theorem word_guard {w : List ℕ} {x y v : ℕ}
    (hn : 10≤w.length/2) (hh : w.length/2≤2*v) (hv : 0<v)
    (ht : w.getLast?=some 1) (hd : ∀ i∈w,i≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (hz : ∃ z, x=3^v*z ∧ ¬3∣z) :
    1139≤w.length/2-v ∧ 29*v≤225*(w.length/2-v)+995 ∧
    lengthAt v=w.length ∧ rootAt v=x ∧ recover v=y ∧ pass v=true := by
  have hf := of_word hn hh hv ht hd hx hy hz
  obtain ⟨_,_,hm,_,hu,_⟩ := full_bounds hf
  obtain ⟨hr,hl,hs⟩ := read_back hf.1
  refine ⟨hm,hu,hl,hs,hr,(pass_iff v).mpr ?_⟩
  rwa [hl,hs,hr]

end TailWindow

/-! ## Boundary -/

namespace TailWindow

-- Dropping the floor comparison loses a full offset at the endpoint.
theorem coarse_endpoint :
    (let v:=8863; let m:=1138; let n:=v+m
     n=10001 ∧ 29*v≤225*m+995 ∧ ¬254*(2*v/5)<45*(2*n+1)+150) := by decide

-- This is compatibility with the numerical inequalities only.
theorem retained_endpoint :
    (let v:=8862; let m:=1139; let n:=v+m
     n=10001 ∧ 29*v≤225*m+995 ∧ 254*(2*v/5)<45*(2*n+1)+150) := by decide

example : recover 5=28177 := by decide

-- The proof of the periodic obstruction works for composite moduli too.
example : Obstruction 2 2 0 := by
  refine ⟨8,by decide,by decide,?_⟩
  intro b hb
  interval_cases b <;> decide

-- A positive length and the leading trit prevent the zero valuation case.
example : ¬High 0 1 1 1 := fun h => (Nat.lt_irrefl _) h.positive

end TailWindow
