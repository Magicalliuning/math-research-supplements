import BlockCarry

namespace HalfRuns
/-!
Certificate for two complementary degree-52 factors of the repunit polynomial.
q and p are specified by their coefficients in increasing order. All finite
identities below are checked by the Lean kernel (decide).
-/
namespace Grow

def eval (t : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::l => a+t*eval t l

def psum : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a::l,b::m => (a+b) :: psum l m

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::l,m => psum (m.map (a*·)) (0 :: pmul l m)

theorem eval_sum (t : ℤ) (a b : List ℤ) :
    eval t (psum a b) = eval t a + eval t b := by
  induction a generalizing b with
  | nil => simp [psum,eval]
  | cons x l ih =>
    cases b with
    | nil => simp [psum,eval]
    | cons y m => simp only [psum,eval,ih]; ring

theorem eval_scale (t a : ℤ) (l : List ℤ) :
    eval t (l.map (a*·)) = a*eval t l := by
  induction l with
  | nil => simp [eval]
  | cons b m ih => simp only [List.map_cons,eval,ih]; ring

theorem eval_mul (t : ℤ) (a b : List ℤ) :
    eval t (pmul a b) = eval t a * eval t b := by
  induction a with
  | nil => simp [eval,pmul]
  | cons x l ih => simp only [pmul,eval_sum,eval_scale,eval,ih]; ring

theorem eval_ones (t : ℤ) (n : ℕ) :
    (t-1)*eval t (List.replicate n 1) = t^n-1 := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [List.replicate_succ,eval,pow_succ]
    linear_combination t*ih

def pc : List ℤ := [1,2,3,3,3,1,-1,-4,-5,-6,-5,-4,-1,1,3,4,5,5,4,3,1,0,-2,-2,-3,-2,
  -3,-2,-3,-2,-2,0,1,3,4,5,5,4,3,1,-1,-4,-5,-6,-5,-4,-1,1,3,3,3,2]
def qc : List ℤ := [1,-1,0,1,-1,2,-1,0,1,-1,3,-2,1,1,-1,3,-2,2,0,0,3,-3,3,0,0,3,
  -3,3,0,0,3,-3,3,0,0,2,-2,3,-1,1,1,-2,3,-1,1,0,-1,2,-1,1,0,-1]

def p : List ℤ := pc ++ [1]
def q : List ℤ := qc ++ [1]
def P (t : ℤ) : ℤ := eval t p
def Q (t : ℤ) : ℤ := eval t q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem product_certificate : pmul p q = List.replicate 105 1 := by decide

theorem product (t : ℤ) : (t-1)*P t*Q t = t^105-1 := by
  rw [mul_assoc,P,Q,← eval_mul,product_certificate,eval_ones]

theorem p_jet (t : ℤ) : P t ≡ 1+2*t+3*t^2 [ZMOD t^3] := by
  have h : p = 1::2::3::p.drop 3 := by decide
  unfold P
  rw [h,eval,eval,eval]
  exact Int.modEq_iff_dvd.mpr ⟨-eval t (p.drop 3),by ring⟩

theorem q_jet (t : ℤ) : Q t ≡ 1-t [ZMOD t^3] := by
  have h : q = 1::(-1)::0::q.drop 3 := by decide
  unfold Q
  rw [h,eval,eval,eval]
  exact Int.modEq_iff_dvd.mpr ⟨-eval t (q.drop 3),by ring⟩

theorem eval_cong {t s m : ℤ} (h : t ≡ s [ZMOD m]) (l : List ℤ) :
    eval t l ≡ eval s l [ZMOD m] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons a l ih =>
    rw [eval,eval]
    exact (h.mul ih).add_left a

theorem eval_monic (t : ℤ) (l : List ℤ) :
    eval t (l++[1]) = t^l.length + eval t l := by
  induction l with
  | nil => simp [eval]
  | cons a l ih =>
    rw [List.cons_append,eval,eval,ih,List.length_cons,pow_succ]
    ring

def bounded (l : List ℤ) : Bool := l.all fun x => decide (-6 ≤ x ∧ x ≤ 6)

theorem eval_small {t : ℤ} (ht : 7 ≤ t) {l : List ℤ} (hl : bounded l = true) :
    -6*(t^l.length-1) ≤ (t-1)*eval t l ∧ (t-1)*eval t l ≤ 6*(t^l.length-1) := by
  induction l with
  | nil => simp [eval]
  | cons a l ih =>
    have hb : (-6 ≤ a ∧ a ≤ 6) ∧ bounded l = true := by simpa [bounded] using hl
    obtain ⟨h1,h2⟩ := ih hb.2
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t by omega)
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t by omega)
    have h5 := mul_le_mul_of_nonneg_left hb.1.1 (show 0 ≤ t-1 by omega)
    have h6 := mul_le_mul_of_nonneg_left hb.1.2 (show 0 ≤ t-1 by omega)
    rw [List.length_cons,eval,pow_succ]
    constructor <;> linarith only [h3,h4,h5,h6]

theorem eval_error {t : ℤ} (ht : 7 ≤ t) {l : List ℤ} (hl : bounded l = true)
    (hn : l.length = 52) :
    (t-7)*t^51 < eval t (l++[1]) ∧ eval t (l++[1]) < (t+7)*t^51 := by
  rw [eval_monic,hn]
  obtain ⟨h1,h2⟩ := eval_small ht hl
  rw [hn] at h1 h2
  have h3 := mul_nonneg (show 0 ≤ t-7 by omega)
    (show 0 ≤ t^51 from pow_nonneg (by omega) _)
  constructor <;> apply lt_of_mul_lt_mul_left _ (show 0 ≤ t-1 by omega) <;>
    linarith only [h1,h2,h3]

end Grow
namespace Grow

theorem pow_change (t k : ℤ) (n : ℕ) :
    (t+k)^(n+1) ≡ t^(n+1)+(n+1:ℤ)*t^n*k [ZMOD k^2] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (t+k) (n+1)]
    refine (ih.mul_right (t+k)).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((n:ℤ)+1)*t^n,?_⟩
    push_cast
    rw [pow_succ t (n+1),pow_succ t n]
    ring

theorem shifted_factor {t k : ℤ} (l : List ℤ) (h : k ∣ eval t l) :
    k ∣ eval (t+k) l := by
  have hm : t ≡ t+k [ZMOD k] := Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
  have hw := (eval_cong hm l).dvd
  have hd := dvd_add hw h
  rwa [sub_add_cancel] at hd

theorem common_105 {t k : ℤ} (hk : k ≠ 0) (hp : k ∣ P t) (hq : k ∣ Q t) :
    k ∣ 105 := by
  have h1 : k^2 ∣ t^105-1 := by
    rw [← product, mul_assoc, sq k]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hp hq) _
  have h2 : k^2 ∣ (t+k)^105-1 := by
    rw [← product, mul_assoc, sq k]
    exact dvd_mul_of_dvd_right
      (mul_dvd_mul (shifted_factor p hp) (shifted_factor q hq)) _
  have h3 : (t+k)^105 ≡ t^105+105*t^104*k [ZMOD k^2] := pow_change t k 104
  have h4 : k^2 ∣ 105*t^104*k := by
    have hh := dvd_add (dvd_sub h2 h1) h3.dvd
    rw [show (t+k)^105-1-(t^105-1)+(t^105+105*t^104*k-(t+k)^105) = 105*t^104*k by ring] at hh
    exact hh
  rw [sq] at h4
  have h5 := (mul_dvd_mul_iff_right hk).mp h4
  have h6 := dvd_mul_of_dvd_left h5 t
  have h7 := dvd_mul_of_dvd_right ((dvd_pow_self k (by decide : 2 ≠ 0)).trans h1) 105
  have h8 := dvd_sub h6 h7
  rwa [show 105*t^104*t-105*(t^105-1) = 105 by ring] at h8

theorem eval_residue (m t : ℤ) (l : List ℤ) (hd : m ∣ eval t l) :
    m ∣ eval (t%m) l := by
  have hm : t%m ≡ t [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨t/m,by linear_combination -(Int.emod_add_mul_ediv t m)⟩
  have h := dvd_sub hd (eval_cong hm l).dvd
  rwa [sub_sub_cancel] at h

set_option maxRecDepth 8192 in
theorem p_no_seven (t : ℤ) : ¬ (7:ℤ) ∣ P t := by
  intro hd
  have hm := eval_residue 7 t p hd
  have hl := Int.emod_nonneg t (by decide : (7:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos t (by decide : (0:ℤ)<7)
  revert hm
  interval_cases t%7 <;> decide

set_option maxRecDepth 8192 in
theorem q_no_five (t : ℤ) : ¬ (5:ℤ) ∣ Q t := by
  intro hd
  have hm := eval_residue 5 t q hd
  have hl := Int.emod_nonneg t (by decide : (5:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos t (by decide : (0:ℤ)<5)
  revert hm
  interval_cases t%5 <;> decide

set_option maxRecDepth 8192 in
theorem p_at_one : P 1 = 5 := by decide
set_option maxRecDepth 8192 in
theorem q_at_one : Q 1 = 21 := by decide

end Grow
namespace Grow

/-- The least positive exponent giving a return; no external order table. -/
def ExactOrder (n m : ℕ) : Prop :=
  0 < n ∧ 3^n ≡ 1 [MOD m] ∧ ∀ k : ℕ, 0 < k → k < n → ¬ 3^k ≡ 1 [MOD m]

theorem return_mod {m a i j : ℕ} (hi : a^i ≡ 1 [MOD m]) (hj : a^j ≡ 1 [MOD m]) :
    a^(j%i) ≡ 1 [MOD m] := by
  have h : a^(j%i) * (a^i)^(j/i) ≡ a^(j%i) * 1^(j/i) [MOD m] :=
    (Nat.ModEq.refl _).mul (hi.pow (j/i))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at h
  exact h.symm.trans hj

theorem return_gcd {m a : ℕ} (i j : ℕ) (hi : a^i ≡ 1 [MOD m]) (hj : a^j ≡ 1 [MOD m]) :
    a^(i.gcd j) ≡ 1 [MOD m] := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases h0 : i = 0
    · simpa [h0] using hj
    rw [Nat.gcd_rec]
    exact ih (j%i) (Nat.mod_lt j (by omega)) i (return_mod hi hj) hi

theorem ExactOrder.return_dvd {n m i : ℕ} (he : ExactOrder n m)
    (hi : 3^i ≡ 1 [MOD m]) : n ∣ i := by
  by_contra hn
  have hb : 0 < i%n := by
    by_contra! hh
    exact hn (Nat.dvd_of_mod_eq_zero (by omega))
  exact he.2.2 _ hb (Nat.mod_lt _ he.1) (return_mod he.2.1 hi)

theorem small_gcd_105 {k : ℕ} (hk : 0 < k) (hk' : k < 105) :
    0 < k.gcd 105 ∧ k.gcd 105 ≤ 35 := by
  have hi := Nat.le_of_dvd hk (Nat.gcd_dvd_left k 105)
  obtain ⟨z,hz⟩ := Nat.gcd_dvd_right k 105
  have h1 : 0 < k.gcd 105 := Nat.gcd_pos_of_pos_left _ hk
  have h3 : 3 ≤ z := by
    by_contra! hn
    interval_cases z <;> norm_num at hz <;> omega
  have hm := Nat.mul_le_mul_left (k.gcd 105) h3
  omega

/-- An old full order, a factor retained, and the size of the new factor
suffice to give the full order after an odd 105-fold increase. -/
theorem order_grows {n d D : ℕ} (ho : ExactOrder n d) (hd : d ∣ D)
    (hbig : (3^n)^35 < D) (hprod : 3^(105*n) ≡ 1 [MOD D]) :
    ExactOrder (105*n) D := by
  refine ⟨Nat.mul_pos (by decide) ho.1,hprod,?_⟩
  intro i hi hi' he
  obtain ⟨k,rfl⟩ := ho.return_dvd (he.of_dvd hd)
  have hk : 0 < k := Nat.pos_of_mul_pos_left hi
  have hk' : k < 105 := by
    rw [mul_comm 105] at hi'
    exact Nat.lt_of_mul_lt_mul_left hi'
  obtain ⟨hs,hb⟩ := small_gcd_105 hk hk'
  rw [pow_mul] at he
  rw [mul_comm 105,pow_mul] at hprod
  have hg := return_gcd k 105 he hprod
  have h0 : 1 < 3^n := one_lt_pow₀ (by decide) ho.1.ne'
  have h1 : (1:ℕ) < (3^n)^(k.gcd 105) := one_lt_pow₀ h0 hs.ne'
  have h2 := Nat.pow_le_pow_right (show 0<3^n by omega) hb
  have h3 := (Nat.modEq_iff_dvd' h1.le).mp hg.symm
  have h4 := Nat.le_of_dvd (by omega : 0 < (3^n)^(k.gcd 105)-1) h3
  omega

theorem order16_d : ExactOrder 16 1930 := by
  refine ⟨by decide,by decide,?_⟩
  intro k hk hk'
  interval_cases k <;> decide

theorem order16_e : ExactOrder 16 11152 := by
  refine ⟨by decide,by decide,?_⟩
  intro k hk hk'
  interval_cases k <;> decide

theorem order27_d : ExactOrder 27 894781 := by
  refine ⟨by decide,by decide,?_⟩
  intro k hk hk'
  interval_cases k <;> decide

theorem order27_e : ExactOrder 27 4261153 := by
  refine ⟨by decide,by decide,?_⟩
  intro k hk hk'
  interval_cases k <;> decide

end Grow
namespace Grow

/-- The two seeds have different parities. The extra two small-prime
conditions make the same orientation iterable at even length. -/
structure Seed (n D E : ℕ) : Prop where
  n2 : 2 ≤ n
  de : 3^n = 2*D*E+1
  big : 100 ≤ D
  lo : 9*D < 2*E
  hi : 5*E < 29*D
  parity : (D%2=1 ∧ E%2=1) ∨ (D%4=2 ∧ E%4=0)
  short : E%3 = D%3 ∧ E%9 ≠ D%9
  common : ∀ k : ℕ, k ∣ D → k ∣ E → k ∣ 2
  free : ¬7 ∣ D ∧ ¬5 ∣ E
  od : ExactOrder n D
  oe : ExactOrder n E

theorem start16 : Seed 16 1930 11152 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,
    by decide,order16_d,order16_e⟩
  intro k hd he
  exact (Nat.dvd_gcd hd he).trans (by decide)

theorem start27 : Seed 27 894781 4261153 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,
    by decide,order27_d,order27_e⟩
  intro k hd he
  exact (Nat.dvd_gcd hd he).trans (by decide)

theorem cone_window {n D E x y : ℕ} (ht : 3^n=2*D*E+1)
    (hd : 100 ≤ D) (hl : 9*D < 2*E) (hu : 5*E < 29*D)
    (hD : D+x=y) (hE : y+x=E) : SFAWindow n x y := by
  have ht' : (3:ℤ)^n=2*(D:ℤ)*E+1 := by exact_mod_cast ht
  have he : (E:ℤ)-D=2*x := by omega
  have hx : ((E:ℤ)-D)^2=4*(x:ℤ)^2 := by rw [he]; ring
  have hy : (y:ℤ)^2-(x:ℤ)^2=(D:ℤ)*E := by
    rw [show (D:ℤ)=y-x by omega,show (E:ℤ)=y+x by omega]
    ring
  have h1 := mul_nonneg (show 0 ≤ 2*(E:ℤ)-9*D by omega)
    (show 0 ≤ 6*(E:ℤ)-D by omega)
  have h2 := mul_nonneg (show 0 ≤ 29*(D:ℤ)-5*E by omega)
    (show 0 ≤ 5*(E:ℤ)-D by omega)
  have h3 : 100 ≤ (D:ℤ)^2 := by nlinarith only [show (100:ℤ) ≤ D by omega]
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show 2*(y:ℤ)^2+1=2*(x:ℤ)^2+3^n by linarith only [ht',hy])
  · exact_mod_cast (show 2*(x:ℤ)^2 < 3^n by linarith only [hx,h2,h3,ht'])
  · exact_mod_cast (show (3:ℤ)^n ≤ 3*(x:ℤ)^2 by linarith only [hx,h1,h3,ht'])

theorem Seed.roots {n D E : ℕ} (hs : Seed n D E) :
    ∃ x y : ℕ, D+x=y ∧ y+x=E ∧ SFAWindow n x y ∧
      x.Coprime y ∧ 3 ∣ x ∧ ¬ 9 ∣ x := by
  have h1 := hs.big
  have h2 := hs.lo
  have hp := hs.parity
  let x := (E-D)/2
  let y := D+x
  have he : y+x=E := by dsimp [y,x]; omega
  have hd : D+x=y := rfl
  have h3 := hs.short
  refine ⟨x,y,hd,he,cone_window hs.de hs.big hs.lo hs.hi hd he,?_,by omega,by omega⟩
  let k := x.gcd y
  have hkx : k ∣ x := Nat.gcd_dvd_left _ _
  have hky : k ∣ y := Nat.gcd_dvd_right _ _
  have hkd : k ∣ D := by
    rw [show D=y-x by omega]
    exact Nat.dvd_sub hky hkx
  have hke : k ∣ E := by rw [← he]; exact dvd_add hky hkx
  have hk := hs.common k hkd hke
  have hb := Nat.le_of_dvd (by decide : 0<2) hk
  have hk0 : 0 < k := Nat.gcd_pos_of_pos_right _ (by omega)
  change k=1
  by_contra! hh
  have he2 : k=2 := by omega
  rw [he2] at hkx hky
  omega

theorem Seed.level {n D E : ℕ} (hs : Seed n D E) : 800*D+8 < 3^n := by
  have hd := hs.big
  have hl := hs.lo
  have h := Nat.mul_le_mul_left (2*D) (show 451 ≤ E by omega)
  have h' : 800*D+8 < 2*D*E+1 := by nlinarith only [hd,h]
  exact h'.trans_eq hs.de.symm

end Grow
namespace Grow

def Close (T A : ℕ) : Prop :=
  T^35 < A ∧ T*T^51 < A+7*T^51 ∧ A < T*T^51+7*T^51

theorem close_comparison {T A B u v : ℕ}
    (ha : Close T A) (hb : Close T B) (hu : u < v) (ht : 7*(u+v)<T) : u*A < v*B := by
  have h1 := Nat.mul_le_mul_left u ha.2.2.le
  have h2 := Nat.mul_le_mul_left v hb.2.1.le
  have h3 := Nat.mul_le_mul_right (T*T^51) hu
  have ht0 : 0 < T := by omega
  have h4 := Nat.mul_lt_mul_of_pos_right ht (show 0<T^51 by positivity)
  linarith only [h1,h2,h3,h4]

theorem transfer_mod {a b m : ℕ} (he : b ≡ 1 [MOD m]) : a*b ≡ a [MOD m] := by
  have h := (Nat.ModEq.refl a).mul he
  rwa [mul_one] at h

theorem preserve_parity {D E A B : ℕ}
    (hp : (D%2=1 ∧ E%2=1) ∨ (D%4=2 ∧ E%4=0)) (ha : A%2=1) (hb : B%2=1) :
    ((D*A)%2=1 ∧ (E*B)%2=1) ∨ ((D*A)%4=2 ∧ (E*B)%4=0) := by
  rcases hp with ⟨hd,he⟩|⟨hd,he⟩
  · left
    rw [Nat.mul_mod,Nat.mul_mod E,hd,he,ha,hb]
    decide
  · right
    rw [Nat.mul_mod,Nat.mul_mod E,hd,he]
    omega

theorem Seed.advance {n D E A B : ℕ} (hs : Seed n D E)
    (ha : Close (3^n) A) (hb : Close (3^n) B) (he : (3^n-1)*A*B+1=(3^n)^105)
    (ha2 : A%2=1) (hb2 : B%2=1)
    (ha9 : A ≡ 1 [MOD 9]) (hb9 : B ≡ 1 [MOD 9])
    (hac : A.Coprime B) (hda : D.Coprime B) (heb : E.Coprime A)
    (h7 : ¬7 ∣ D*A) (h5 : ¬5 ∣ E*B) :
    Seed (105*n) (D*A) (E*B) := by
  have hD := hs.big
  have hL := hs.lo
  have hU := hs.hi
  have hT := hs.level
  have hA := ha.1
  have hB := hb.1
  have hE : 0<E := by omega
  have hA' : 1≤A := by omega
  have hB' : 1≤B := by omega
  have hprod : 3^(105*n)=2*(D*A)*(E*B)+1 := by
    rw [mul_comm 105,pow_mul,← he,show 3^n-1=2*D*E by have := hs.de; omega]
    ring
  have hdn : D ≤ D*A := le_mul_of_one_le_right (Nat.zero_le D) hA'
  have hdb : A ≤ D*A := le_mul_of_one_le_left (Nat.zero_le A) (by omega)
  have heb' : B ≤ E*B := le_mul_of_one_le_left (Nat.zero_le B) hE
  have ho : ∀ d : ℕ, d ∣ 2*(D*A)*(E*B) → 3^(105*n) ≡ 1 [MOD d] := by
    intro d hd
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show 1≤3^(105*n) by omega)).mpr
    rwa [hprod,Nat.add_sub_cancel]
  refine ⟨by have := hs.n2; omega,hprod,by omega,?_,?_,preserve_parity hs.parity ha2 hb2,
    ?_,?_,⟨h7,h5⟩,?_,?_⟩
  · rw [← mul_assoc,← mul_assoc]
    exact close_comparison ha hb hL (by omega)
  · rw [← mul_assoc,← mul_assoc]
    exact close_comparison hb ha hU (by omega)
  · have h1 : (D*A)%9=D%9 := transfer_mod ha9
    have h2 : (E*B)%9=E%9 := transfer_mod hb9
    have h3 := hs.short
    omega
  · intro k h1 h2
    have hk1 := Nat.Coprime.of_dvd_left h2 (heb.mul_left hac.symm)
    have hk2 := Nat.Coprime.of_dvd_left h1 (hda.mul_left hac)
    exact hs.common k (hk1.dvd_of_dvd_mul_right h1) (hk2.dvd_of_dvd_mul_right h2)
  · exact order_grows hs.od (dvd_mul_right _ _) (lt_of_lt_of_le hA hdb)
      (ho _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  · exact order_grows hs.oe (dvd_mul_right _ _) (lt_of_lt_of_le hB heb') (ho _ (dvd_mul_left _ _))

end Grow
namespace Grow

structure Split (T A B : ℕ) : Prop where
  pval : (A:ℤ)=P T
  qval : (B:ℤ)=Q T
  pa : Close T A
  qb : Close T B
  ident : (T-1)*A*B+1=T^105
  ab : A.Coprime B
  a2 : A%2=1
  b2 : B%2=1
  a9 : A ≡ 1 [MOD 9]
  b9 : B ≡ 1 [MOD 9]
  a7 : ¬7 ∣ A
  b5 : ¬5 ∣ B

theorem close_abs {T : ℕ} {z : ℤ} (ht : 9≤T)
    (h : ((T:ℤ)-7)*(T:ℤ)^51 < z ∧ z < ((T:ℤ)+7)*(T:ℤ)^51) :
    (z.toNat:ℤ)=z ∧ Close T z.toNat := by
  have ht0 : 0 < T := by omega
  have h1 : (T:ℤ)^35 ≤ (T:ℤ)^51 :=
    pow_le_pow_right₀ (by omega) (by decide)
  have h2 : (T:ℤ)^51 ≤ ((T:ℤ)-7)*(T:ℤ)^51 :=
    le_mul_of_one_le_left (by positivity) (by omega)
  have h3 : 0 < (T:ℤ)^35 := by positivity
  have hm : (z.toNat:ℤ)=z := Int.toNat_of_nonneg (by omega)
  refine ⟨hm,?_,?_,?_⟩
  · exact_mod_cast (show (T:ℤ)^35 < (z.toNat:ℤ) by omega)
  · exact_mod_cast (show (T:ℤ)*T^51 < (z.toNat:ℤ)+7*T^51 by rw [hm]; linarith only [h.1])
  · exact_mod_cast (show (z.toNat:ℤ)<(T:ℤ)*T^51+7*T^51 by rw [hm]; linarith only [h.2])

theorem close_product {T A B : ℕ} (ht : 9≤T) (ha : (A:ℤ)=P T) (hb : (B:ℤ)=Q T) :
    (T-1)*A*B+1=T^105 := by
  have h : ((T:ℤ)-1)*A*B+1=(T:ℤ)^105 := by rw [ha,hb,product]; ring
  rw [show (T:ℤ)-1=((T-1:ℕ):ℤ) by omega] at h
  exact_mod_cast h

theorem close_coprime {T A B : ℕ} (h3 : 3 ∣ T)
    (ha : (A:ℤ)=P T) (hb : (B:ℤ)=Q T) (hA : 0 < A)
    (h7 : ¬7 ∣ A) (h5 : ¬5 ∣ B) : A.Coprime B := by
  let k := A.gcd B
  have ha1 : k ∣ A := Nat.gcd_dvd_left _ _
  have hb1 : k ∣ B := Nat.gcd_dvd_right _ _
  have h0 : 0 < k := Nat.gcd_pos_of_pos_left _ hA
  have hg : (k:ℤ) ∣ 105 := common_105 (t:=T) (by omega)
    (by rw [← ha]; exact_mod_cast ha1) (by rw [← hb]; exact_mod_cast hb1)
  have hkp : k ∣ 105 := by exact_mod_cast hg
  have h3a : ¬3 ∣ A := by
    intro hh
    have hd : (3:ℤ) ∣ P T := by rw [← ha]; exact_mod_cast hh
    have hu := eval_residue 3 T p hd
    rw [show (T:ℤ)%3=0 by omega] at hu
    have h1 : eval 0 p = 1 := by rw [show p=1::p.drop 1 by decide,eval]; ring
    rw [h1] at hu
    omega
  have hc3 : k.Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => h3a (h.trans ha1))).symm
  have hc5 : k.Coprime 5 := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    (fun h => h5 (h.trans hb1))).symm
  have hc7 : k.Coprime 7 := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
    (fun h => h7 (h.trans ha1))).symm
  exact (hc3.mul_right (hc5.mul_right hc7)).eq_one_of_dvd hkp

theorem make_split {n : ℕ} (hn : 2≤n) : ∃ A B : ℕ, Split (3^n) A B := by
  let T : ℕ := 3^n
  have h9 : 9 ∣ T := pow_dvd_pow 3 hn
  have ht : 9 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  have hodd : (T:ℤ) ≡ 1 [ZMOD 2] := by
    have hu := (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow n
    simpa [T] using hu
  let A := (P T).toNat
  let B := (Q T).toNat
  have hp : ((T:ℤ)-7)*(T:ℤ)^51 < P T ∧ P T < ((T:ℤ)+7)*T^51 :=
    eval_error (l:=pc) (by omega) (by decide) (by decide)
  have hq : ((T:ℤ)-7)*(T:ℤ)^51 < Q T ∧ Q T < ((T:ℤ)+7)*T^51 :=
    eval_error (l:=qc) (by omega) (by decide) (by decide)
  obtain ⟨ha,hca⟩ := close_abs ht hp
  obtain ⟨hb,hcb⟩ := close_abs ht hq
  change (A:ℤ)=P T at ha
  change (B:ℤ)=Q T at hb
  have h7 : ¬7 ∣ A := by
    intro hh
    apply p_no_seven T
    rw [← ha]
    exact_mod_cast hh
  have h5 : ¬5 ∣ B := by
    intro hh
    apply q_no_five T
    rw [← hb]
    exact_mod_cast hh
  have h3 : 3 ∣ T := by omega
  have hA : 0 < A := lt_of_le_of_lt (Nat.zero_le _) hca.1
  have h9' : (T:ℤ) ≡ 0 [ZMOD 9] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h9)
  refine ⟨A,B,ha,hb,hca,hcb,close_product ht ha hb,
    close_coprime h3 ha hb hA h7 h5,?_,?_,?_,?_,h7,h5⟩
  · have h : (A:ℤ) ≡ 5 [ZMOD 2] := by
      rw [ha,← p_at_one]
      exact eval_cong hodd p
    change (A:ℤ)%2=5%2 at h
    omega
  · have h : (B:ℤ) ≡ 21 [ZMOD 2] := by
      rw [hb,← q_at_one]
      exact eval_cong hodd q
    change (B:ℤ)%2=21%2 at h
    omega
  · apply Int.natCast_modEq_iff.mp
    rw [ha]
    have h1 : eval 0 p = 1 := by rw [show p=1::p.drop 1 by decide,eval]; ring
    exact (eval_cong h9' p).trans (by rw [h1]; decide)
  · apply Int.natCast_modEq_iff.mp
    rw [hb]
    have h1 : eval 0 q = 1 := by rw [show q=1::q.drop 1 by decide,eval]; ring
    exact (eval_cong h9' q).trans (by rw [h1]; decide)

end Grow
namespace Grow

theorem cop_residue {m C b : ℕ} (hc : m.Coprime b) (he : (C:ℤ) ≡ b [ZMOD m]) :
    m.Coprime C := by
  let k := m.gcd C
  have hk : k ∣ m := Nat.gcd_dvd_left _ _
  have hk' : k ∣ C := Nat.gcd_dvd_right _ _
  have h0 := he.of_dvd (Int.natCast_dvd_natCast.mpr hk)
  have hb : k ∣ b :=
    Int.natCast_dvd_natCast.mp (h0.dvd_iff.mp (Int.natCast_dvd_natCast.mpr hk'))
  exact (hc.of_dvd_left hk).eq_one_of_dvd hb

theorem Split.cop_p {T A B u : ℕ} (sp : Split T A B)
    (hc : ¬5 ∣ u) (hu : u ∣ T-1) (ht : 0 < T) : u.Coprime A := by
  have h1 : (T:ℤ) ≡ 1 [ZMOD u] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,show (T:ℤ)-1=((T-1:ℕ):ℤ) by omega]
    exact_mod_cast hu
  apply cop_residue ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hc).symm
  rw [sp.pval]
  exact (eval_cong h1 p).trans (by change P 1 ≡ (↑(5:ℕ):ℤ) [ZMOD u]; rw [p_at_one]; rfl)

theorem Split.cop_q {T A B u : ℕ} (sp : Split T A B) (h3 : 3 ∣ T)
    (hc : ¬7 ∣ u) (hu : u ∣ T-1) (ht : 0 < T) : u.Coprime B := by
  have h1 : (T:ℤ) ≡ 1 [ZMOD u] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,show (T:ℤ)-1=((T-1:ℕ):ℤ) by omega]
    exact_mod_cast hu
  have h3u : ¬3 ∣ u := by
    intro hd
    have hh := hd.trans hu
    omega
  have h21 : u.Coprime 21 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3u).symm.mul_right
      ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr hc).symm
  apply cop_residue h21
  rw [sp.qval]
  exact (eval_cong h1 q).trans (by change Q 1 ≡ (↑(21:ℕ):ℤ) [ZMOD u]; rw [q_at_one]; rfl)

theorem Seed.divs {n D E : ℕ} (hs : Seed n D E) : D ∣ 3^n-1 ∧ E ∣ 3^n-1 := by
  rw [hs.de,Nat.add_sub_cancel]
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,dvd_mul_left _ _⟩

theorem Seed.next {n D E A B : ℕ} (hs : Seed n D E) (sp : Split (3^n) A B) :
    Seed (105*n) (D*A) (E*B) := by
  have hD := hs.free.1
  have hE := hs.free.2
  have h3 := dvd_pow_self 3 (by have := hs.n2; omega : n ≠ 0)
  have h7 : ¬7 ∣ D*A := fun h => ((show Nat.Prime 7 by decide).dvd_mul.mp h).elim hD sp.a7
  have h5 : ¬5 ∣ E*B := fun h => ((show Nat.Prime 5 by decide).dvd_mul.mp h).elim hE sp.b5
  exact hs.advance sp.pa sp.qb sp.ident sp.a2 sp.b2 sp.a9 sp.b9 sp.ab
    (sp.cop_q h3 hD hs.divs.1 (by positivity)) (sp.cop_p hE hs.divs.2 (by positivity)) h7 h5

theorem tower {n D E : ℕ} (hs : Seed n D E) (k : ℕ) :
    ∃ u v : ℕ, Seed (105^k*n) u v := by
  induction k with
  | zero => simpa using (show ∃ u v : ℕ, Seed n u v from ⟨D,E,hs⟩)
  | succ k ih =>
    obtain ⟨d,e,h⟩ := ih
    obtain ⟨a,b,sp⟩ := make_split h.n2
    rw [pow_succ',mul_assoc]
    exact ⟨_,_,h.next sp⟩

/-- Φ₅ Φ₁₀₅ on D and the complementary factors on E.
The displayed sites refer to the *new* window. -/
theorem Seed.witness {n D E : ℕ} (hs : Seed n D E) :
    ∃ x y : ℕ, SFAWindow (105*n) x y ∧ x.Coprime y ∧ 3 ∣ x ∧ ¬9 ∣ x ∧
      ExactOrder (105*n) (y-x) ∧ ExactOrder (105*n) (y+x) ∧
      SFAFirst (105*n) (x^2) ∧ (x^2/3^(3*n-2)%3=2 ∨ x^2/3^(3*n-1)%3=2) ∧
      (D%2=1 → x^2/3^(3*n-1)%3=2) := by
  obtain ⟨A,B,sp⟩ := make_split hs.n2
  have h := hs.next sp
  obtain ⟨x,y,hd,he,hw,hc,h3,h9⟩ := h.roots
  obtain ⟨s,t,hD,hE,_⟩ := hs.roots
  have hv : ((y:ℤ)+x)^2 ≡ (E:ℤ)^2*(1-3^n)^2 [ZMOD 3^(3*n)] := by
    have he' : (y:ℤ)+x=(E:ℤ)*B := by exact_mod_cast he
    rw [he',sp.qval,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_comm 3 n,pow_mul]
    exact ((q_jet (3^n)).pow 2).mul_left _
  have hj := hs.big
  have hl := hs.lo
  have hu := hs.hi
  have hn := hs.n2
  have hsite := window_embedded (by omega) hs.de (by omega) (by omega) (by omega)
    ⟨s,by omega⟩ (by omega) hw hv
  exact ⟨x,y,hw,hc,h3,h9,by rw [show y-x=D*A by omega]; exact h.od,
    by rw [he]; exact h.oe,hsite⟩

theorem family {N D E : ℕ} (hs : Seed N D E) (k : ℕ) :
    let n := 105^k*N
    ∃ x y : ℕ, SFAWindow (105*n) x y ∧ x.Coprime y ∧ 3 ∣ x ∧ ¬9 ∣ x ∧
      ExactOrder (105*n) (y-x) ∧ ExactOrder (105*n) (y+x) ∧
      SFAFirst (105*n) (x^2) ∧ (x^2/3^(3*n-2)%3=2 ∨ x^2/3^(3*n-1)%3=2) := by
  obtain ⟨d,e,h⟩ := tower hs k
  obtain ⟨x,y,hw,hc,h3,h9,hd,he,hf,ht,_⟩ := h.witness
  exact ⟨x,y,hw,hc,h3,h9,hd,he,hf,ht⟩

end Grow
namespace Grow

/-- Arithmetic collision of rotations, even without an all-legal word. -/
def UniqueSums (L X : ℕ) : Prop :=
  ∀ a b c d : ℕ, a<L → b<L → c<L → d<L →
    X*(3^a+3^b) ≡ X*(3^c+3^d) [MOD 3^L-1] →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem sorted_powers {a b c d : ℕ} (ha : a≤b) (hc : c≤d)
    (he : 3^a+3^b=3^c+3^d) : a=c ∧ b=d := by
  have h1 := Nat.pow_le_pow_right (by decide : 0<3) ha
  have h2 := Nat.pow_le_pow_right (by decide : 0<3) hc
  have h3 : 0<3^b := by positivity
  have h4 : 0<3^d := by positivity
  have h5 : 0<3^a := by positivity
  have h6 : 0<3^c := by positivity
  have hbd : b=d := by
    rcases lt_trichotomy b d with h|h|h
    · have hh := Nat.pow_le_pow_right (by decide : 0<3) (show b+1≤d by omega)
      rw [pow_succ] at hh
      omega
    · exact h
    · have hh := Nat.pow_le_pow_right (by decide : 0<3) (show d+1≤b by omega)
      rw [pow_succ] at hh
      omega
  rw [hbd] at he
  refine ⟨?_,hbd⟩
  rcases lt_trichotomy a c with h|h|h
  · have := Nat.pow_lt_pow_right (by decide : 1<3) h
    omega
  · exact h
  · have := Nat.pow_lt_pow_right (by decide : 1<3) h
    omega

theorem unique_powers {a b c d : ℕ} (he : 3^a+3^b=3^c+3^d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
  · exact .inl (sorted_powers hab hcd he)
  · rw [add_comm (3^c)] at he
    exact .inr (sorted_powers hab hcd he)
  · rw [add_comm (3^a)] at he
    exact .inr (sorted_powers hab hcd he).symm
  · rw [add_comm (3^a),add_comm (3^c)] at he
    exact .inl (sorted_powers hab hcd he).symm

theorem pow_sum_small {a b L : ℕ} (ha : a<L) (hb : b<L) (hL : 2≤L) :
    3^a+3^b < 3^L-1 := by
  have h1 := Nat.pow_le_pow_right (by decide : 0<3) (show a+1 ≤ L by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0<3) (show b+1 ≤ L by omega)
  have h3 := Nat.pow_le_pow_right (by decide : 0<3) hL
  rw [pow_succ] at h1 h2
  norm_num at h3
  omega

theorem two_return {q x : ℕ} {r : ℤ} (hc : x.Coprime q)
    (ho : x.Coprime 2 ∨ q.Coprime 2) (hr : 2 ∣ r)
    (hm : ((2*q:ℕ):ℤ) ∣ ((x:ℤ)^2)*r) : ((2*q:ℕ):ℤ) ∣ r := by
  rcases ho with h|h
  · have hp := cast_coprime_cancel (t:=r) ((h.mul_right hc).symm.pow_right 2)
    rw [Nat.cast_pow] at hp
    exact hp hm
  · have hp := cast_coprime_cancel (t:=r) (hc.symm.pow_right 2)
    rw [Nat.cast_pow] at hp
    have hd : (q:ℤ) ∣ r := hp ((Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)).trans hm)
    obtain ⟨k,hk⟩ := hr
    rw [hk] at hd ⊢
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have hh := cast_coprime_cancel (t:=k) h
    rw [Nat.cast_ofNat] at hh
    exact mul_dvd_mul (dvd_refl _) (hh hd)

theorem no_collision {L x y : ℕ} (hL : 2≤L) (hw : SFAWindow L x y)
    (hc : x.Coprime y) : UniqueSums L (x^2) := by
  let q := y^2-x^2
  have hh := hw.1
  have hpos : 1 ≤ 3^L := by
    have hh0 : 0 < 3^L := by positivity
    omega
  have hq : q+x^2=y^2 := by dsimp [q]; omega
  have he : 3^L-1=2*q := by omega
  have hg : x.Coprime q := by
    let g := x.gcd q
    have hd : g ∣ x := Nat.gcd_dvd_left _ _
    have hd' : g ∣ q := Nat.gcd_dvd_right _ _
    have hd2 : g ∣ y^2 := by
      rw [← hq]
      exact dvd_add hd' (hd.trans (dvd_pow_self _ (by decide : 2≠0)))
    exact ((hc.pow_right 2).of_dvd_left hd).eq_one_of_dvd hd2
  have ho : x.Coprime 2 ∨ q.Coprime 2 := by
    by_cases hx : 2 ∣ x
    · right
      refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
      intro hq'
      have h := (hg.of_dvd_left hx).eq_one_of_dvd hq'
      omega
    · exact .inl (Nat.prime_two.coprime_iff_not_dvd.mpr hx).symm
  intro a b c d ha hb hc' hd hm
  rw [he,Nat.modEq_iff_dvd,Nat.cast_mul (x^2),Nat.cast_mul (x^2),← mul_sub,Nat.cast_pow] at hm
  have hEven : (2:ℤ) ∣ ((↑(3^c+3^d:ℕ):ℤ)- ↑(3^a+3^b:ℕ)) := by
    obtain ⟨ka,hka⟩ := three_pow_odd a
    obtain ⟨kb,hkb⟩ := three_pow_odd b
    obtain ⟨kc,hkc⟩ := three_pow_odd c
    obtain ⟨kd,hkd⟩ := three_pow_odd d
    push_cast
    omega
  have hdv := two_return hg ho hEven hm
  rw [← he] at hdv
  have hmod := Nat.modEq_iff_dvd.mpr hdv
  change (3^a+3^b)%(3^L-1)=(3^c+3^d)%(3^L-1) at hmod
  rw [Nat.mod_eq_of_lt (pow_sum_small ha hb hL),
    Nat.mod_eq_of_lt (pow_sum_small hc' hd hL)] at hmod
  exact unique_powers hmod

end Grow
namespace Grow

/-- Full-order actual windows, not legal counterexamples. The final disjunction
points to a new digit in the third block, not necessarily the first illegal one. -/
def ExampleAt (n : ℕ) : Prop :=
  ∃ x y : ℕ, SFAWindow (105*n) x y ∧ x.Coprime y ∧ 3 ∣ x ∧ ¬9 ∣ x ∧
    ExactOrder (105*n) (y-x) ∧ ExactOrder (105*n) (y+x) ∧
    UniqueSums (105*n) (x^2) ∧ SFAFirst (105*n) (x^2) ∧
    (x^2/3^(3*n-2)%3=2 ∨ x^2/3^(3*n-1)%3=2)

theorem controlled_family {N D E : ℕ} (hs : Seed N D E) (k : ℕ) :
    ExampleAt (105^k*N) := by
  obtain ⟨x,y,hw,hc,h3,h9,hd,he,hf,ht⟩ := family hs k
  have hn : 0<N := by have := hs.n2; omega
  have hb : 0 < 105^k*N := by positivity
  exact ⟨x,y,hw,hc,h3,h9,hd,he,no_collision (by omega) hw hc,hf,ht⟩

theorem both_towers (k : ℕ) :
    ExampleAt (105^k*16) ∧ ExampleAt (105^k*27) :=
  ⟨controlled_family start16 k,controlled_family start27 k⟩

theorem unbounded_towers (B : ℕ) :
    ∃ n m : ℕ, B<n ∧ B<m ∧ n%2=0 ∧ m%2=1 ∧ ExampleAt n ∧ ExampleAt m := by
  have h1 : B < 105^B := by
    induction B with
    | zero => decide
    | succ B ih => rw [pow_succ]; omega
  have h2 : 105^B%2=1 := by
    clear h1
    induction B with
    | zero => decide
    | succ B ih => rw [pow_succ,Nat.mul_mod,ih]
  exact ⟨105^B*16,105^B*27,by omega,by omega,by omega,by omega,both_towers B⟩

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.eval_sum
#print axioms HalfRuns.Grow.eval_scale
#print axioms HalfRuns.Grow.eval_mul
#print axioms HalfRuns.Grow.eval_ones
#print axioms HalfRuns.Grow.product_certificate
#print axioms HalfRuns.Grow.product
#print axioms HalfRuns.Grow.p_jet
#print axioms HalfRuns.Grow.q_jet
#print axioms HalfRuns.Grow.eval_cong
#print axioms HalfRuns.Grow.eval_monic
#print axioms HalfRuns.Grow.eval_small
#print axioms HalfRuns.Grow.eval_error
#print axioms HalfRuns.Grow.pow_change
#print axioms HalfRuns.Grow.shifted_factor
#print axioms HalfRuns.Grow.common_105
#print axioms HalfRuns.Grow.eval_residue
#print axioms HalfRuns.Grow.p_no_seven
#print axioms HalfRuns.Grow.q_no_five
#print axioms HalfRuns.Grow.p_at_one
#print axioms HalfRuns.Grow.q_at_one
#print axioms HalfRuns.Grow.return_mod
#print axioms HalfRuns.Grow.return_gcd
#print axioms HalfRuns.Grow.ExactOrder.return_dvd
#print axioms HalfRuns.Grow.small_gcd_105
#print axioms HalfRuns.Grow.order_grows
#print axioms HalfRuns.Grow.order16_d
#print axioms HalfRuns.Grow.order16_e
#print axioms HalfRuns.Grow.order27_d
#print axioms HalfRuns.Grow.order27_e
#print axioms HalfRuns.Grow.start16
#print axioms HalfRuns.Grow.start27
#print axioms HalfRuns.Grow.cone_window
#print axioms HalfRuns.Grow.Seed.roots
#print axioms HalfRuns.Grow.Seed.level
#print axioms HalfRuns.Grow.close_comparison
#print axioms HalfRuns.Grow.transfer_mod
#print axioms HalfRuns.Grow.preserve_parity
#print axioms HalfRuns.Grow.Seed.advance
#print axioms HalfRuns.Grow.close_abs
#print axioms HalfRuns.Grow.close_product
#print axioms HalfRuns.Grow.close_coprime
#print axioms HalfRuns.Grow.make_split
#print axioms HalfRuns.Grow.cop_residue
#print axioms HalfRuns.Grow.Split.cop_p
#print axioms HalfRuns.Grow.Split.cop_q
#print axioms HalfRuns.Grow.Seed.divs
#print axioms HalfRuns.Grow.Seed.next
#print axioms HalfRuns.Grow.tower
#print axioms HalfRuns.Grow.Seed.witness
#print axioms HalfRuns.Grow.family
#print axioms HalfRuns.Grow.sorted_powers
#print axioms HalfRuns.Grow.unique_powers
#print axioms HalfRuns.Grow.pow_sum_small
#print axioms HalfRuns.Grow.two_return
#print axioms HalfRuns.Grow.no_collision
#print axioms HalfRuns.Grow.controlled_family
#print axioms HalfRuns.Grow.both_towers
#print axioms HalfRuns.Grow.unbounded_towers
