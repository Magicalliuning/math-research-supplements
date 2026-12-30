import Integer
/-! A proof-producing alternative to enumerating the predecessor radius.
The low 95 bits are payload. The high bit is the signed guard. -/
namespace Mesh.Packed
def B : ℤ := 2^96
def H : ℤ := 2^95

def pack (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  match n with
  | 0 => 0
  | n+1 => f 0+B*pack n (fun i => f (i+1))

theorem nonneg {n : ℕ} {f : ℕ → ℤ} (hp : ∀ i < n, 0 ≤ f i) : 0 ≤ pack n f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (hp 0 (by omega)) (mul_nonneg (by norm_num [B] : 0 ≤ B)
      (ih (f:=fun i => f (i+1)) fun i hi => hp _ (by omega)))

theorem lane {n : ℕ} {f : ℕ → ℤ} (hp : ∀ i < n, 0 ≤ f i ∧ f i < B)
    {i : ℕ} (hi : i < n) :
    (pack n f).toNat.testBit (95+96*i) = decide (H ≤ f i) := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    let g := fun i => f (i+1)
    have h := hp 0 (by omega)
    have hg : ∀ j < n, 0 ≤ g j ∧ g j < B := fun j hj => hp _ (by omega)
    have nn := nonneg (f:=g) fun j hj => (hg j hj).1
    have x : (pack (n+1) f).toNat = (f 0).toNat+2^96*(pack n g).toNat := by
      have v := nonneg (f:=f) (n:=n+1) fun j hj => (hp j hj).1
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg v]
      push_cast
      rw [Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg nn]
      rfl
    have small : (f 0).toNat < 2^96 := by unfold B at h; omega
    rw [x]
    cases i with
    | zero =>
      have e : ((f 0).toNat+2^96*(pack n g).toNat)%2^96 = (f 0).toNat := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
      have z := congrArg (fun r : ℕ => r.testBit 95) e
      change Nat.testBit _ 95 = _ at z
      rw [Nat.testBit_mod_two_pow] at z
      change Nat.testBit _ 95 = decide (H ≤ f 0)
      rw [show decide (95 < 96) = true by decide,Bool.true_and] at z
      rw [z,Nat.testBit_eq_decide_div_mod_eq]
      unfold H
      apply decide_eq_decide.mpr
      omega
    | succ i =>
      rw [show 95+96*(i+1) = (95+96*i)+96 by omega,← Nat.testBit_div_two_pow,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2^96),Nat.div_eq_of_lt small,zero_add]
      exact ih hg (by omega : i < n)

def guard (n : ℕ) := (pack n (fun _ => H)).toNat
def good (n : ℕ) (v : ℤ) : Bool := decide ((v.toNat &&& guard n) = guard n)

theorem signed {n : ℕ} {f : ℕ → ℤ} (bound : ∀ i < n, |f i| < H)
    (pass : good n (pack n (fun i => H+f i)) = true) :
    ∀ i < n, 0 ≤ f i := by
  intro i hi
  have q := of_decide_eq_true pass
  have y := congrArg (fun r : ℕ => r.testBit (95+96*i)) q
  have m : ∀ _ : ℕ, 0 ≤ H ∧ H < B := by intro; norm_num [H,B]
  have d : ∀ j < n, 0 ≤ H+f j ∧ H+f j < B := by
    intro j hj
    have v := abs_lt.mp (bound j hj)
    unfold H B at *
    omega
  have g : (guard n).testBit (95+96*i) = true :=
    (lane (n:=n) (f:=fun _ => H) (fun j _ => m j) hi).trans (by simp)
  rw [Nat.testBit_and,g,Bool.and_true,lane d hi] at y
  have z := of_decide_eq_true y
  omega

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  d : ℤ

def lin (s T : ℤ) (l : Line) (m : ℕ) : Coeff :=
  ⟨4*s*s*scale*T-4*s*m*l.v*s-scale*(4*s*s-1),
   -4*scale*l.b*s-4*s*m*l.u,
   -4*scale*l.a,
   -(scale*max 0 (-l.a)),
   -(4*s*s*scale)⟩

def Coeff.atN (p : Coeff) (t d v : ℤ) :=
  p.a+p.b*t+p.c*t^2+p.e*d+p.d*v

def Coeff.bound (p : Coeff) (R : ℕ) :=
  |p.a|+|p.b| * sqR R+|p.c| * (sqR R)^2+|p.e| * (2*(R:ℤ)+1)^2+|p.d| * 2147483648

theorem safe (p : Coeff) (R V : ℕ) {i : ℕ} (hi : i ≤ R) :
    |p.atN (node R i) (delta R i) (digit V i)| ≤ p.bound R := by
  have ni : (i:ℤ) ≤ R := by exact_mod_cast hi
  have rn : (0:ℤ) ≤ R := by omega
  have u : |node R i| ≤ sqR R := by
    unfold node sqR
    rw [abs_le]
    constructor
    · nlinarith only [mul_nonneg (show 0 ≤ (i:ℤ) by omega) (sub_nonneg.mpr ni),sq_nonneg (R:ℤ)]
    · linarith only [sq_nonneg ((R:ℤ)-i)]
  have v : |delta R i| ≤ (2*(R:ℤ)+1)^2 := by
    unfold delta
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by omega) (by omega) _
  have w : |digit V i| ≤ 2147483648 := by
    unfold digit
    rw [abs_le]
    have := Nat.mod_lt (V / (2^(32*i))) (by decide : 0 < 4294967296)
    omega
  unfold Coeff.atN Coeff.bound
  apply (abs_add_le _ _).trans
  apply add_le_add _ (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left w (abs_nonneg _))
  apply (abs_add_le _ _).trans
  apply add_le_add _ (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left v (abs_nonneg _))
  apply (abs_add_le _ _).trans
  apply add_le_add _ (by rw [abs_mul,abs_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) u _) (abs_nonneg _))
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left u (abs_nonneg _))

theorem ceiling (x : ℤ) {d : ℤ} (hd : 0 < d) : ceilQ x d * d ≤ x + d - 1 := by
  have y := Int.emod_lt_of_pos (-x) hd
  have v := Int.emod_add_mul_ediv (-x) d
  unfold ceilQ
  linarith only [show (-x)%d+1 ≤ d by omega,v]

theorem robust {s t d v T : ℤ} {l : Line} {m : ℕ} (hs : 0 < s)
    (h : 0 ≤ (lin s T l m).atN t d v) : check s t d v T l m = true := by
  have u := ceiling (4*(l.a*t+l.b*s)*t+max 0 (-l.a)*d) (show 0 < 4*s*s by positivity)
  unfold Coeff.atN lin scale at h
  apply decide_eq_true
  apply le_of_mul_le_mul_left _ (show 0 < 4*s by positivity)
  unfold slip charge scale
  linarith only [h,u]

def Coeff.combine (p : Coeff) (n : ℕ) (t d v : ℕ → ℤ) :=
  (H+p.a)*pack n (fun _ => 1)+p.b*pack n t+
    p.c*pack n (fun i => (t i)^2)+p.e*pack n d+p.d*pack n v

theorem combine (p : Coeff) (n : ℕ) (t d v : ℕ → ℤ) :
    p.combine n t d v = pack n (fun i => H+p.atN (t i) (d i) (v i)) := by
  induction n generalizing t d v with
  | zero => simp [Coeff.combine,pack]
  | succ n ih =>
    have z := ih (fun i => t (i+1)) (fun i => d (i+1)) (fun i => v (i+1))
    unfold Coeff.combine at *
    simp only [pack]
    rw [← z]
    unfold Coeff.atN
    ring

def quick (R V : ℕ) (T : ℤ) (l : Line) (m : ℕ) : Bool :=
  let p := lin (sqR R) T l m
  decide (0 < R ∧ p.bound R < H) &&
    good (R+1) (p.combine (R+1) (node R) (delta R) (digit V))

theorem sufficient {R V : ℕ} {T : ℤ} {l : Line} {m : ℕ}
    (pass : quick R V T l m = true) : row R V T l m = true := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq,combine] at pass
  have r := pass.1.1
  have z := signed (fun i hi =>
    lt_of_le_of_lt (safe _ R V (Nat.le_of_lt_succ hi)) pass.1.2) pass.2
  exact List.all_eq_true.mpr (fun i hi =>
    robust (by unfold sqR; positivity) (z i (List.mem_range.mp hi)))

def hybrid (R j : ℕ) (d : Dual) (V : Bool → ℕ) (T : Bool → Bool → ℤ)
    (E : Bool → Bool → Edge) : Bool :=
  [false,true].all fun a => [false,true].all fun b => [false,true].all fun c =>
    let i := j+c.toNat
    let l := line (sqR R) (node R i) (delta R i) (E a b) d.fan
    quick R (V a) (T b c) l d.m || row R (V a) (T b c) l d.m

theorem hybridSound {R j : ℕ} {d : Dual} {V : Bool → ℕ} {T : Bool → Bool → ℤ}
    {E : Bool → Bool → Edge} (pass : hybrid R j d V T E = true) :
    box R j d V T E = true := by
  simp only [hybrid,box,List.all_eq_true,Bool.or_eq_true] at *
  intro a ha b hb c hc
  exact (pass a ha b hb c hc).elim sufficient id

end Mesh.Packed
