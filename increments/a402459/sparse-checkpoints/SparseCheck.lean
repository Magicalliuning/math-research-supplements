import IntervalPacking

namespace Checkpoint
open OddPacking

/-- Relative to the scale 3^n, both window sizes lie in these two open intervals. -/
def Size (P y : ℕ) : Prop :=
  (9*P<10*y ∧ y<P) ∨ (79*P<50*y ∧ 50*y<87*P)

variable {n e v x y a b k r : ℕ}

theorem valid (h : Window n e v x y) (hv : n≤2*v) : Size (3^n) y := by
  have h0 := h.base
  rcases (show e=0 ∨ e=1 by have := h.bit;omega) with h1|h1
  · have ht := h.height.2.2 h1
    have hh := h.top
    have he := h.eq
    have hp : 27≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h0
    have h3 : (3:ℕ)^(2*n+e-1)*3=(3^n)^2 := by
      rw [←pow_succ,show 2*n+e-1+1=n*2 by omega,pow_mul]
    rw [h1,add_zero,mul_comm 2 n,pow_mul] at he
    refine .inl ⟨?_,ht⟩
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    nlinarith
  · subst e
    exact .inr (h.odd le_rfl hv).bounds

theorem two_roots (hk : 0<k) (hy : y<3^k) (hr : r<3^k)
    (hd : 3^k∣2*y^2+1) (he : 3^k∣2*r^2+1) :
    y=r ∨ y=3^k-r := by
  have aux {s t : ℕ} (hs : s<3^k) (ht : t<3^k) (hl : t ≤ s)
      (h1 : 3^k∣2*s^2+1) (h2 : 3^k∣2*t^2+1) : s=t ∨ s+t=3^k := by
    rcases root_sign hk h1 h2 hl with h|⟨j,hj⟩
    · have := Nat.eq_zero_of_dvd_of_lt h (by omega)
      omega
    · rcases (show j=0 ∨ j=1 ∨ 2≤j by omega) with h|h|h
      · rw [h,mul_zero] at hj;omega
      · rw [h,mul_one] at hj;omega
      · have := Nat.mul_le_mul_left (3^k) h
        omega
  rcases le_total r y with hl|hl
  · have := aux hy hr hl hd he
    omega
  · have := aux hr hy hl he hd
    omega

/-- A residue at k can cover a whole interval. The short first
intervals can also be ruled out using the two more precise size bands. -/
def Miss (a b _k r : ℕ) : Prop :=
  2*3^b≤r ∨ (a=b ∧ ¬Size (3^a) r)

instance (a b k r : ℕ) : Decidable (Miss a b k r) := by unfold Miss Size;infer_instance

def Guard (a b k r : ℕ) : Prop :=
  b<k ∧ k+10000≤2*a ∧ r<3^k ∧ (2*r^2+1)%3^k=0 ∧
  Miss a b k r ∧ Miss a b k (3^k-r)

instance (a b k r : ℕ) : Decidable (Guard a b k r) := by unfold Guard;infer_instance

theorem reject (hc : Guard a b k r) (hw : Window n e v x y)
    (hm : n-v≤5000) (ha : a≤n) (hb : n≤b) : False := by
  obtain ⟨hk,hl,hr,hd,h1,h2⟩ := hc
  have hs := valid hw (by omega)
  have hy : y<2*3^b :=
    hw.height.2.1.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
  have he : y<3^k := by
    have ht := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk
    rw [pow_succ] at ht
    omega
  have hh := two_roots (by omega : 0<k) he hr
    ((pow_dvd_pow _ (by omega : k≤2*v)).trans hw.val) (Nat.dvd_of_mod_eq_zero hd)
  have bad : Miss a b k y := hh.elim (fun h => h.symm ▸ h1) (fun h => h.symm ▸ h2)
  rcases bad with h|⟨h,h'⟩
  · omega
  · rw [show a=n by omega] at h'
    exact h' hs

/-- The generator is used only to find the residue. Each certificate
checks the defining congruence directly, independently of this algorithm. -/
def seed : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let q := 3^(2^j)
    let z := seed j
    (z + z*(2*z^2+1)*((q+1)/2))%(q*q)

def pick (k : ℕ) := seed 17 % 3^k


theorem stamp10001 : Guard 10001 10001 10002 (pick 10002) := by
  decide +kernel

theorem stamp10002 : Guard 10002 10002 10004 (pick 10004) := by
  decide +kernel

theorem stamp10003 : Guard 10003 10004 10006 (pick 10006) := by
  decide +kernel

theorem stamp10005 : Guard 10005 10005 10010 (pick 10010) := by
  decide +kernel

theorem stamp10006 : Guard 10006 10010 10012 (pick 10012) := by
  decide +kernel

theorem stamp10011 : Guard 10011 10014 10022 (pick 10022) := by
  decide +kernel

theorem stamp10015 : Guard 10015 10022 10030 (pick 10030) := by
  decide +kernel

theorem stamp10023 : Guard 10023 10038 10046 (pick 10046) := by
  decide +kernel

theorem stamp10039 : Guard 10039 10070 10078 (pick 10078) := by
  decide +kernel

theorem stamp10071 : Guard 10071 10134 10142 (pick 10142) := by
  decide +kernel

theorem stamp10135 : Guard 10135 10262 10270 (pick 10270) := by
  decide +kernel

theorem stamp10263 : Guard 10263 10518 10526 (pick 10526) := by
  decide +kernel

theorem stamp10519 : Guard 10519 11030 11038 (pick 11038) := by
  decide +kernel

theorem stamp11031 : Guard 11031 12054 12062 (pick 12062) := by
  decide +kernel

theorem stamp12055 : Guard 12055 14102 14110 (pick 14110) := by
  decide +kernel

theorem stamp14103 : Guard 14103 18198 18206 (pick 18206) := by
  decide +kernel

theorem stamp18199 : Guard 18199 26390 26398 (pick 26398) := by
  decide +kernel

theorem stamp26391 : Guard 26391 42774 42782 (pick 42782) := by
  decide +kernel

theorem stamp42775 : Guard 42775 43827 75550 (pick 75550) := by
  decide +kernel

theorem exclude (h : Window n e v x y) (hm : n-v≤5000)
    (hl : 10001≤n) (hu : n≤43827) : False := by
  by_cases h10001 : n≤10001
  · exact reject stamp10001 h hm (by omega) h10001
  by_cases h10002 : n≤10002
  · exact reject stamp10002 h hm (by omega) h10002
  by_cases h10004 : n≤10004
  · exact reject stamp10003 h hm (by omega) h10004
  by_cases h10005 : n≤10005
  · exact reject stamp10005 h hm (by omega) h10005
  by_cases h10010 : n≤10010
  · exact reject stamp10006 h hm (by omega) h10010
  by_cases h10014 : n≤10014
  · exact reject stamp10011 h hm (by omega) h10014
  by_cases h10022 : n≤10022
  · exact reject stamp10015 h hm (by omega) h10022
  by_cases h10038 : n≤10038
  · exact reject stamp10023 h hm (by omega) h10038
  by_cases h10070 : n≤10070
  · exact reject stamp10039 h hm (by omega) h10070
  by_cases h10134 : n≤10134
  · exact reject stamp10071 h hm (by omega) h10134
  by_cases h10262 : n≤10262
  · exact reject stamp10135 h hm (by omega) h10262
  by_cases h10518 : n≤10518
  · exact reject stamp10263 h hm (by omega) h10518
  by_cases h11030 : n≤11030
  · exact reject stamp10519 h hm (by omega) h11030
  by_cases h12054 : n≤12054
  · exact reject stamp11031 h hm (by omega) h12054
  by_cases h14102 : n≤14102
  · exact reject stamp12055 h hm (by omega) h14102
  by_cases h18198 : n≤18198
  · exact reject stamp14103 h hm (by omega) h18198
  by_cases h26390 : n≤26390
  · exact reject stamp18199 h hm (by omega) h26390
  by_cases h42774 : n≤42774
  · exact reject stamp26391 h hm (by omega) h42774
  exact reject stamp42775 h hm (by omega) (by omega)

open TailWindow

theorem large {v n x y e : ℕ} (h : Window n e v x y) (hn : 10001≤n) :
    5001 ≤ n-v := by
  by_contra! hm
  have he := h.bit
  have hv : v≤n := by
    by_contra! hv
    have hp := Nat.le_of_dvd (by omega : 0<2*y^2+1) h.val
    have hs := h.size
    have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ))
      (show 2*n+e+1≤2*v by omega)
    rw [pow_succ] at hh
    omega
  have h0 := frontier hn (by omega) (by omega : n=v+(n-v)) h.size h.val
  have ht : n≤43827 := by omega
  exact exclude h (by omega) hn ht

theorem canonical_bound {v n x y e : ℕ} (h : Full v (2*n+e) x y) (he : e≤1) :
    5001≤n-v := by
  have hn := (full_bounds h).1
  rw [show (2*n+e)/2=n by omega] at hn
  have hh := h.1
  have hq := (lift_one hh).of_dvd (pow_dvd_pow 3 (by omega : 2*v≤2*v+1))
  have hd := Nat.modEq_zero_iff_dvd.mp (hq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ 2)))
  exact large (show Window n e v x y from
    ⟨by omega,he,hh.relation,hh.top,hh.size,hd⟩) hn

theorem odd_zero {m v u y : ℕ} (hn : 10≤v+m) (hv : m≤v)
    (hb : 2*(u^2+2*3^m*u)<3^(2*m))
    (hd : ∀ i, (u^2+2*3^m*u)/3^i%3≤1)
    (he : 2*y^2+1=3^(2*v)*(2*(3^m+u)^2+3*3^(2*m))) :
    5001 ≤ m ∧ 29*v≤225*m+995 := by
  have h := stripped hn hv hb hd he
  have hh := h.bounds
  have htop : 3^(2*(v+m)+1-1)≤(3^v*(3^m+u))^2 := by
    rw [Nat.add_sub_cancel,mul_comm 2 (v+m),pow_mul,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
  have h0 : Window (v+m) 1 v (3^v*(3^m+u)) y :=
    ⟨by omega,by decide,h.shift,htop,h.target,h.divides⟩
  have := large h0 hh.1
  omega

theorem words {w : List ℕ} {x y v : ℕ}
    (hn : 10≤w.length/2) (hh : w.length/2≤2*v) (hv : 0<v)
    (ht : w.getLast?=some 1) (hd : ∀ i∈w,i≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (hz : ∃ z, x=3^v*z ∧ ¬3∣z) : 5001≤w.length/2-v := by
  have hf := of_word hn hh hv ht hd hx hy hz
  have hg : Full v (2*(w.length/2)+w.length%2) x y := by
    rw [Nat.div_add_mod]
    exact hf
  exact canonical_bound hg (by omega)

end Checkpoint

#print axioms Checkpoint.Size
#print axioms Checkpoint.valid
#print axioms Checkpoint.two_roots
#print axioms Checkpoint.Miss
#print axioms Checkpoint.Guard
#print axioms Checkpoint.reject
#print axioms Checkpoint.seed
#print axioms Checkpoint.pick
#print axioms Checkpoint.stamp10001
#print axioms Checkpoint.stamp10002
#print axioms Checkpoint.stamp10003
#print axioms Checkpoint.stamp10005
#print axioms Checkpoint.stamp10006
#print axioms Checkpoint.stamp10011
#print axioms Checkpoint.stamp10015
#print axioms Checkpoint.stamp10023
#print axioms Checkpoint.stamp10039
#print axioms Checkpoint.stamp10071
#print axioms Checkpoint.stamp10135
#print axioms Checkpoint.stamp10263
#print axioms Checkpoint.stamp10519
#print axioms Checkpoint.stamp11031
#print axioms Checkpoint.stamp12055
#print axioms Checkpoint.stamp14103
#print axioms Checkpoint.stamp18199
#print axioms Checkpoint.stamp26391
#print axioms Checkpoint.stamp42775
#print axioms Checkpoint.exclude
#print axioms Checkpoint.large
#print axioms Checkpoint.canonical_bound
#print axioms Checkpoint.odd_zero
#print axioms Checkpoint.words
