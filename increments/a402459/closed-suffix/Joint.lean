import Mathlib

/-!
Cross-length suffix recovery at the closed upper endpoints.
Liuning Peng (@Magicalliuning) with OpenAI Codex.
-/

namespace Overlap

/-- Compare arbitrary base-three lengths, without primitivity or order hypotheses. -/
structure Win (n e x y : ℕ) : Prop where
  base : 3≤n
  bit : e≤1
  shift : 2*y^2+1=2*x^2+3^(2*n+e)
  top : 3^(2*n+e-1)≤x^2
  size : y^2<3^(2*n+e)

variable {k n m x y u z e : ℕ}

theorem lo_even (h : Win n 0 x y) :
    9*3^n<10*y ∧ y<3^n := by
  have he := h.shift
  have ht := h.top
  have hb := h.base
  have hs := h.size
  have hv : (3:ℕ)^(2*n-1)*3=(3^n)^2 := by
    rw [←pow_succ, Nat.sub_add_cancel (by omega : 1≤2*n),mul_comm 2 n,pow_mul]
  rw [add_zero,mul_comm 2 n,pow_mul] at he hs
  rw [add_zero] at ht
  have hp : 27≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hb
  constructor
  · by_contra! hl
    have := Nat.pow_le_pow_left hl 2
    nlinarith
  · by_contra! hl
    have := Nat.pow_le_pow_left hl 2
    omega

theorem lo_odd (h : Win n 1 x y) :
    79*3^n<50*y ∧ 50*y<87*3^n := by
  have he := h.shift
  have ht := h.top
  have hs := h.size
  have hp : 27≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h.base
  rw [pow_succ' 3 (2*n),mul_comm 2 n,pow_mul] at he hs
  rw [Nat.add_sub_cancel,mul_comm 2 n,pow_mul] at ht
  constructor
  · by_contra! hl
    have := Nat.pow_le_pow_left hl 2
    nlinarith
  · by_contra! hl
    have := Nat.pow_le_pow_left hl 2
    nlinarith

theorem oriented (h : Win n e x y) (g : Win m e u z)
    (hk : 0<k) (hl : k≤2*n+e) (hr : k≤2*m+e)
    (hd : x^2%3^k=u^2%3^k) (hzy : z≤y) :
    3^k∣y-z ∨ 3^k∣y+z := by
  have hm : u^2 ≡ x^2 [MOD 3^k] := hd.symm
  have hs : 2*z^2+1 ≡ 2*y^2+1 [MOD 3^k] := by
    rw [h.shift,g.shift]
    exact (hm.mul_left 2).add ((Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hr)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hl)).symm)
  have hv := h.shift
  have sq3 (a : ℕ) : a^2%3=0 ∨ a^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : a%3=0 ∨ a%3=1 ∨ a%3=2) with he|he|he <;> rw [he] <;> decide
  have hy : ¬3∣y := by
    intro hh
    have := dvd_pow hh (by decide : 2≠0)
    have := dvd_pow_self 3 (by omega : 2*n+e≠0)
    have := sq3 x
    omega
  have hi := Nat.pow_le_pow_left hzy 2
  have hd' := (Nat.modEq_iff_dvd' (by omega : 2*z^2+1≤2*y^2+1)).mp hs
  have ht : 2*y^2+1-(2*z^2+1)=2*((y-z)*(y+z)) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hzy
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [ht] at hd'
  have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬3∣2)).pow_left _).dvd_of_dvd_mul_left hd'
  by_cases ha : 3∣y+z
  · have ht : ¬3∣y-z := by omega
    exact .inr (((Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left _).dvd_of_dvd_mul_left hc)
  · exact .inl (((Nat.prime_three.coprime_iff_not_dvd.mpr ha).pow_left _).dvd_of_dvd_mul_right hc)

end Overlap

namespace Overlap
variable {k n m x y u z e : ℕ}

/-- An interval test on the root. The trit index need not be a midpoint. -/
theorem forbidden {P Q A U j : ℕ}
    (h : 5*P*Q+3*U^2<6*A*P*U) (hh : A*U≤Q)
    (_hp : 0<P) (_hq : 0<Q) (ha : 0<A)
    (hk : P*Q=3^(j+1)) (ht : P=Q*(n+2)) (hy : y+U=A*P) :
    y^2/3^j%3=0 := by
  let D := 3^j
  have hD : 0<D := by unfold D;positivity
  have hR : P*Q=D*3 := hk
  let w := A^2*(n+2)
  have hw : 2≤w := by
    have : 1≤A^2 := by exact Nat.one_le_pow _ _ ha
    exact le_trans (by omega : 2≤n+2) (Nat.le_mul_of_pos_left _ this)
  have he : y^2+2*A*P*U=A^2*P^2+U^2 := by
    nlinarith only [congrArg (fun z => z^2) hy,congrArg (fun z => 2*z*U) hy]
  have hv : A^2*P^2=w*(D*3) := by
    unfold w
    rw [← hR,ht]
    ring
  have hl : 3*(w-2)*D≤y^2 := by
    have hc := Nat.mul_le_mul_left (2*P) hh
    have hb := congrArg (fun z => z*(D*3)) (Nat.sub_add_cancel hw)
    linarith only [he,hR,hv,hb,hc,Nat.zero_le (U^2)]
  have hu : y^2<(3*(w-2)+1)*D := by
    have hc := congrArg (fun z => z*(D*3)) (Nat.sub_add_cancel hw)
    linarith only [he,h,hR,hv,hc]
  have hc := (Nat.le_div_iff_mul_le hD).mpr hl
  have hd := (Nat.div_lt_iff_lt_mul hD).mpr hu
  change y^2/D%3=0
  omega

theorem even_forbidden (h : Win n 0 x y) (g : Win m 0 u z)
    (hz : y+z=3^n) : y^2/3^(n+m-1)%3=0 := by
  let P := (3:ℕ)^n
  let Q := (3:ℕ)^m
  have hn := lo_even h
  have hm := lo_even g
  have hP : 0<P := by unfold P;positivity
  have hQ : 0<Q := by unfold Q;positivity
  have hp : 9*Q<P := by unfold Q P;omega
  have hv : m<n := by
    by_contra! hh
    have : P≤Q := Nat.pow_le_pow_right (by decide) hh
    omega
  have hr : 2≤3^(n-m) := Nat.one_lt_pow (by omega) (by decide)
  have hR : P=Q*(3^(n-m)-2+2) := by
    unfold P Q
    rw [Nat.sub_add_cancel hr,←pow_add,Nat.add_sub_of_le hv.le]
  have he : 5*P*Q+3*z^2<6*1*P*z := by
    change 9*Q<10*z ∧ z<Q at hm
    have hh := Nat.pow_le_pow_left hm.2.le 2
    linarith only [hh,Nat.mul_lt_mul_of_pos_left hm.1 hP,
      Nat.mul_lt_mul_of_pos_right hp hQ,show 0<Q^2 by positivity]
  apply forbidden he (by simpa using hm.2.le) hP hQ (by decide) _ hR (by simpa using hz)
  unfold P Q
  rw [←pow_add,Nat.sub_add_cancel (by omega : 1≤n+m)]

theorem huge (h : Win n 0 x y) (g : Win m 0 u z)
    (hn : n≤k) (hm : m≤k) (hd : 3^k∣y-z ∨ 3^k∣y+z)
    (hl : z≤y) (hc : ∀ i<2*n, 1≤y^2/3^i%3) : y=z := by
  have hu := lo_even h
  have hv := lo_even g
  have hp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn
  have hq := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hm
  rcases hd with hd|⟨c,hc'⟩
  · have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have h0 : c=1 := by
      rcases (show c=0 ∨ c=1 ∨ 2≤c by omega) with h0|h0|h0
      · rw [h0,mul_zero] at hc';omega
      · exact h0
      · have := Nat.mul_le_mul_left (3^k) h0
        omega
    rw [h0,mul_one] at hc'
    have he : n=k := by
      by_contra! h0
      have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show n+1≤k by omega)
      rw [pow_succ] at hh
      omega
    have := h.base
    rw [←he] at hc'
    have := even_forbidden h g hc'
    have := hc (n+m-1) (by omega)
    omega

end Overlap

namespace Overlap
variable {k n m x y u z e : ℕ}

def OddZones (P y : ℕ) : Prop :=
  0<y ∧ (450*y<87*P ∨ (79*P<150*y ∧ 150*y<87*P) ∨ (79*P<50*y ∧ 50*y<87*P))

theorem zone (h : Win n 1 x y) (hs : n≤k) : OddZones (3^k) y := by
  have h1 := lo_odd h
  have h2 : 0<3^n := by positivity
  refine ⟨by omega,?_⟩
  rcases (show k=n ∨ k=n+1 ∨ n+2≤k by omega) with hh|hh|hh
  · rw [hh]; exact .inr (.inr h1)
  · rw [hh,pow_succ]; exact .inr (.inl (by omega))
  · have ht := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hh
    rw [pow_add] at ht
    exact .inl (by omega)

theorem zones_unique {H : ℕ} (hy : OddZones H y) (hz : OddZones H z)
    (hle : z≤y) (hd : H∣y-z ∨ H∣y+z) : y=z := by
  unfold OddZones at hy hz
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

theorem directed (h : Win n e x y) (g : Win m e u z)
    (hn : n≤k) (hm : m≤k) (ha : k≤2*n+e) (hb : k≤2*m+e)
    (hd : x^2%3^k=u^2%3^k) (hl : z≤y)
    (hc : e=0 → ∀ i<2*n, 1≤y^2/3^i%3) : y=z := by
  have h0 := h.base
  have hh := oriented h g (by omega) ha hb hd hl
  rcases (show e=0 ∨ e=1 by have := h.bit;omega) with he|he
  · subst e
    exact huge h g hn hm hh hl (hc rfl)
  · subst e
    exact zones_unique (zone h hn) (zone g hm) hl hh

theorem unique (h : Win n e x y) (g : Win m e u z)
    (hn : n≤k) (hm : m≤k) (ha : k≤2*n+e) (hb : k≤2*m+e)
    (hd : x^2%3^k=u^2%3^k)
    (hc : e=0 → ∀ i<2*n, 1≤y^2/3^i%3) (hg : e=0 → ∀ i<2*m, 1≤z^2/3^i%3) :
    n=m ∧ x=u ∧ y=z := by
  have hr : y=z := by
    rcases le_total z y with hl|hl
    · exact directed h g hn hm ha hb hd hl hc
    · exact (directed g h hm hn hb ha hd.symm hl hg).symm
  subst z
  have he := h.shift
  have he' := g.shift
  have hs := h.size
  have hs' := g.size
  have hl : n=m := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with hi|hi
    · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2*n+e+1≤2*m+e by omega)
      rw [pow_succ] at this
      omega
    · have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2*m+e+1≤2*n+e by omega)
      rw [pow_succ] at this
      omega
  subst m
  exact ⟨rfl,by nlinarith,rfl⟩

end Overlap

namespace Overlap

theorem sq8 (a : ℕ) : (a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4) ∧
    (a%2=1 ↔ a^2%8=1) := by
  have h := Nat.mod_lt a (by decide : 0<8)
  have hh := Nat.mod_mod_of_dvd a (by decide : 2∣8)
  rw [Nat.pow_mod,←hh]
  interval_cases a%8 <;> decide

theorem even_pow16 (n : ℕ) :
    3^(2*n)%16=if n%2=0 then 1 else 9 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,pow_add,Nat.mul_mod,ih]
    split_ifs <;> omega

theorem plus_one_pow32 {k : ℕ} (hk : k%4=2) :
    3^(2*k)%32=17 := by
  have h1 (a : ℕ) : 3^(8*a)%32=1 := by
    rw [pow_mul,Nat.pow_mod]
    simp
  have ht : 2*k=8*(k/4)+4 := by omega
  rw [ht,pow_add,Nat.mul_mod,h1];decide

variable {x y n k u z m : ℕ}

theorem odd_sign (h : Win n 1 x y) : y%2=1 := by
  have he := h.shift
  have hp := even_pow16 n
  have hv : 3^(2*n+1)%8=3 := by
    rw [pow_succ,Nat.mul_mod,←Nat.mod_mod_of_dvd (3^(2*n)) (by decide : 8∣16),hp]
    split <;> decide
  have := sq8 y
  have := sq8 x
  omega

theorem even_sign (h : Win k 0 x y) (hk : k%4=2) : y%2=1 := by
  have he := h.shift
  rw [add_zero] at he
  have hp := plus_one_pow32 hk
  by_contra! hn
  have hy := sq8 y
  have hx := sq8 x
  have h4 : 2∣y ∧ 2∣x := by omega
  obtain ⟨a,ha⟩ := h4.1
  obtain ⟨b,hb⟩ := h4.2
  rw [ha,hb,mul_pow,mul_pow] at he
  have := sq8 a
  have := sq8 b
  omega

theorem previous_even (h : Win m 0 x y) (hk : k%4=2) (hm : m+1=k) : y%2=0 := by
  have he := h.shift
  rw [add_zero] at he
  have hp := even_pow16 m
  rw [if_neg (by omega : m%2≠0)] at hp
  have := sq8 x
  have := sq8 y
  omega

theorem reflected (h : Win k 0 x y) {j : ℕ}
    (hz : y+z=3^k) (hu : 9*3^j<10*z ∧ z<3^j) :
    y^2/3^(k+j-1)%3=0 ∧ j<k := by
  let P := (3:ℕ)^k
  let Q := (3:ℕ)^j
  have hn := lo_even h
  have hP : 0<P := by unfold P;positivity
  have hQ : 0<Q := by unfold Q;positivity
  have hp : 9*Q<P := by unfold Q P;omega
  have hv : j<k := by
    by_contra! hh
    have : P≤Q := Nat.pow_le_pow_right (by decide) hh
    omega
  have hr : 2≤3^(k-j) := Nat.one_lt_pow (by omega) (by decide)
  have hR : P=Q*(3^(k-j)-2+2) := by
    unfold P Q
    rw [Nat.sub_add_cancel hr,←pow_add,Nat.add_sub_of_le hv.le]
  have he : 5*P*Q+3*z^2<6*1*P*z := by
    change 9*Q<10*z ∧ z<Q at hu
    have hh := Nat.pow_le_pow_left hu.2.le 2
    linarith only [hh,Nat.mul_lt_mul_of_pos_left hu.1 hP,
      Nat.mul_lt_mul_of_pos_right hp hQ,show 0<Q^2 by positivity]
  refine ⟨?_,hv⟩
  apply forbidden he (by simpa using hu.2.le) hP hQ (by decide) _ hR (by simpa using hz)
  unfold P Q
  rw [←pow_add,Nat.sub_add_cancel (by omega : 1≤k+j)]

end Overlap

namespace Overlap

theorem cube {a : ℕ} (ha : a%3=1) (k : ℕ) :
    a^(3^k) ≡ 1 [MOD 3^(k+1)] := by
  induction k with
  | zero => simpa only [pow_zero,zero_add,pow_one] using (show a ≡ 1 [MOD 3] from ha)
  | succ k ih =>
    let b := a^(3^k)
    have hu : b%3=1 := ih.of_dvd (dvd_pow_self 3 (by omega : k+1≠0))
    have hh : 3∣b^2+b+1 := by
      have hb : b^2%3=1 := by rw [Nat.pow_mod,hu]
      omega
    rw [pow_succ 3 k,pow_mul]
    change b^3 ≡ 1 [MOD 3^(k+1+1)]
    rw [Nat.modEq_iff_dvd,pow_succ 3 (k+1)]
    have h1 : ((3^(k+1):ℕ):ℤ) ∣ 1-(b:ℤ) := by
      simpa using (Nat.modEq_iff_dvd.mp (show b ≡ 1 [MOD 3^(k+1)] from ih))
    have h2 : (3:ℤ)∣(b:ℤ)^2+b+1 := by exact_mod_cast hh
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow b,
      show (1:ℤ)-(b:ℤ)^3=(1-b)*((b:ℤ)^2+b+1) by ring]
    exact mul_dvd_mul h1 h2

theorem inverse {k a B : ℕ} (ha : a%3=1) (hb : a<3^k)
    (hs : B ≡ a^2 [MOD 3^k]) :
    B^((3^k+1)/2)%3^k=a := by
  have hp : (3:ℕ)^k%2=1 := by rw [Nat.pow_mod];simp
  have ht := (cube ha k).of_dvd (pow_dvd_pow 3 (by omega : k≤k+1))
  have h1 := hs.pow ((3^k+1)/2)
  rw [←pow_mul,show 2*(((3:ℕ)^k+1)/2)=3^k+1 by omega] at h1
  have h2 := ht.mul_right a
  rw [one_mul] at h2
  rw [pow_succ] at h1
  exact (show B^((3^k+1)/2)%3^k=a%3^k from h1.trans h2).trans (Nat.mod_eq_of_lt hb)


end Overlap

namespace Overlap
variable {k n m e x y u z : ℕ}

def orient (P y : ℕ) := min (y%P) (P-y%P)

theorem orient_low {P : ℕ} (hp : 0<P) (h : 2*y≤P) : orient P y=y := by
  unfold orient
  rw [Nat.mod_eq_of_lt (by omega : y<P)]
  omega

theorem orient_mid {P : ℕ} (h : P≤2*y) (hy : y<P) : orient P y=P-y := by
  unfold orient
  rw [Nat.mod_eq_of_lt hy]
  omega

theorem orient_top {P : ℕ} (h : 3*P≤2*y) (hy : y<2*P) : orient P y=2*P-y := by
  unfold orient
  rw [Nat.mod_eq_sub_mod (by omega : P≤y),Nat.mod_eq_of_lt (by omega : y-P<P)]
  omega

def residue (k D : ℕ) :=
  let P := 3^k
  let a := (D+P/2)^((P+1)/2)%P
  min a (P-a)

theorem actual {P B : ℕ} (hk : 0<k) (hp : P=3^k) (hy : ¬3∣y)
    (hm : B ≡ y^2 [MOD P]) :
    let a := B^((P+1)/2)%P
    min a (P-a)=orient P y := by
  subst P
  have ht : 3∣3^k := dvd_pow_self _ hk.ne'
  have hz := Nat.mod_lt y (by positivity : 0<3^k)
  have hc : y%3^k%3=y%3 := Nat.mod_mod_of_dvd _ ht
  have hq : y%3^k ≡ y [MOD 3^k] := Nat.mod_mod _ _
  have h2 := hm.trans (hq.symm.pow 2)
  dsimp only [orient]
  rcases (show y%3=1 ∨ y%3=2 by omega) with h|h
  · rw [inverse (by omega : y%3^k%3=1) hz h2]
  · have hv : (y%3^k)^2 ≡ (3^k-y%3^k)^2 [MOD 3^k] := by
      rw [Nat.modEq_iff_dvd]
      push_cast [hz.le]
      exact ⟨(3:ℤ)^k-2*((y:ℤ)%3^k),by ring⟩
    have ha : (3^k-y%3^k)%3=1 := by omega
    rw [inverse ha (by omega) (h2.trans hv)]
    omega

theorem unsigned (h : Win n e x y) (hs : n≤k) (hk : k≤2*n+e) :
    residue k (x^2%3^k) = orient (3^k) y := by
  have := h.base
  have h0 : 0<k := by omega
  have he := h.shift
  have sq3 (t : ℕ) : t^2%3=0 ∨ t^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : t%3=0 ∨ t%3=1 ∨ t%3=2) with ht|ht|ht <;> rw [ht] <;> decide
  have hy : ¬3∣y := by
    intro hh
    have := dvd_pow hh (by decide : 2≠0)
    have := dvd_pow_self 3 (by omega : 2*n+e≠0)
    have := sq3 x
    omega
  let L := 2*n+e
  have ho (i : ℕ) : (3:ℕ)^i%2=1 := by rw [Nat.pow_mod];simp
  have hh : y^2=x^2+3^k/2+3^k*(3^(L-k)/2) := by
    have h1 := ho k
    have h2 := ho (L-k)
    have hL : (3:ℕ)^L=3^k*3^(L-k) := by rw [←pow_add,Nat.add_sub_of_le hk]
    have hg := congrArg (fun z : ℕ => 3^k*z) (show 3^(L-k)=2*(3^(L-k)/2)+1 by omega)
    change 2*y^2+1=2*x^2+3^L at he
    linarith only [he,hL,hg,show 3^k=2*(3^k/2)+1 by omega]
  have hm : (x^2%3^k+3^k/2) ≡ y^2 [MOD 3^k] := by
    rw [hh]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_add_mod]
  exact actual h0 rfl hy hm

end Overlap

namespace Overlap

def near (k b : ℕ) := ∃ j : Fin k, 9*3^j.val<10*b ∧ b<3^j.val
instance (k b : ℕ) : Decidable (near k b) := by unfold near;infer_instance

/-- Sign selection without knowing the length or its parity. -/
def pick (k b : ℕ) : ℕ :=
  let P := 3^k
  if 21*P<50*b then P-b
  else if b%2=1 ∧ P<4*b then 2*P-b
  else if b%2=0 ∧ 10*b<P ∧ ¬near k b then P-b
  else b

variable {k n x y : ℕ}

theorem pick_odd (h : Win n 1 x y) (hk : n≤k) :
    pick k (orient (3^k) y)=y := by
  have hl := lo_odd h
  have hy := odd_sign h
  have hp : 0<(3:ℕ)^n := by positivity
  rcases (by omega : n=k ∨ n+1=k ∨ n+2≤k) with he|he|he
  · subst k
    rw [orient_top (by omega : 3*3^n≤2*y) (by omega)]
    unfold pick
    simp only
    split_ifs <;> omega
  · subst k
    rw [pow_succ,orient_mid (by omega : 3^n*3≤2*y) (by omega)]
    unfold pick
    simp only [pow_succ 3 n]
    split_ifs <;> omega
  · have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) he
    rw [pow_add] at hh
    rw [orient_low (by positivity : 0<(3:ℕ)^k) (by omega)]
    unfold pick
    simp only
    split_ifs <;> omega

theorem pick_even (h : Win n 0 x y) (hk : n≤k) (hk' : k%4=2)
    (hc : ∀ i<2*n,1≤y^2/3^i%3) :
    pick k (orient (3^k) y)=y := by
  have hl := lo_even h
  have hp : 0<(3:ℕ)^n := by positivity
  rcases lt_or_eq_of_le hk with he|he
  · have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) he
    rw [pow_succ] at hh
    rw [orient_low (by positivity : 0<(3:ℕ)^k) (by omega)]
    have hu : near k y := ⟨⟨n,he⟩,hl⟩
    have hz : y%2=0 ∨ 4*y≤3^k := by
      rcases (by omega : n+1=k ∨ n+2≤k) with hg|hg
      · exact .inl (previous_even h hk' hg)
      · have hv := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hg
        rw [pow_add] at hv
        omega
    unfold pick
    simp only [hu,not_true_eq_false,and_false,ite_false]
    split_ifs <;> omega
  · subst k
    rw [orient_mid (by omega : 3^n≤2*y) hl.2]
    have ho := even_sign h hk'
    have hq : (3:ℕ)^n%2=1 := by rw [Nat.pow_mod];simp
    have hu : ¬near n (3^n-y) := by
      rintro ⟨j,hj⟩
      have hh := reflected (j:=j.val) h (show y+(3^n-y)=3^n by omega) hj
      have := h.base
      have := hc (n+j.val-1) (by omega)
      omega
    unfold pick
    simp only [hu,not_false_eq_true,and_true]
    split_ifs <;> omega

end Overlap

namespace Overlap
variable {k n m x y e u z f : ℕ}

def root (k D : ℕ) := pick k (residue k D)

def len (k D : ℕ) := Nat.log 3 (2*(root k D)^2+1)

def source (k D : ℕ) :=
  Nat.sqrt ((2*(root k D)^2+1-3^(len k D))/2)

theorem read (h : Win n e x y) (hc : e=0 → ∀ i<2*n,1≤y^2/3^i%3)
    (hk : k%4=2) (hs : n≤k) (hl : k≤2*n+e) :
    root k (x^2%3^k)=y ∧ len k (x^2%3^k)=2*n+e ∧ source k (x^2%3^k)=x := by
  have hy : root k (x^2%3^k)=y := by
    unfold root
    rw [unsigned h hs hl]
    rcases (show e=0 ∨ e=1 by have := h.bit;omega) with he|he
    · subst e
      exact pick_even h hs hk (hc rfl)
    · subst e
      exact pick_odd h hs
  have he := h.shift
  have hv := h.size
  have hL : len k (x^2%3^k)=2*n+e := by
    unfold len
    rw [hy]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ 3 (2*n+e)]
      omega
  refine ⟨hy,hL,?_⟩
  unfold source
  rw [hL,hy,he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2),sq x]
  exact Nat.sqrt_eq x

theorem together (h : Win n e x y) (g : Win m f u z)
    (hc : e=0 → ∀ i<2*n,1≤y^2/3^i%3)
    (hg : f=0 → ∀ i<2*m,1≤z^2/3^i%3)
    (hk : k%4=2) (hn : n≤k) (hm : m≤k) (ha : k≤2*n+e) (hb : k≤2*m+f)
    (hd : x^2%3^k=u^2%3^k) :
    n=m ∧ e=f ∧ x=u ∧ y=z := by
  have ht := read h hc hk hn ha
  have hu := read g hg hk hm hb
  rw [hd] at ht
  have := h.bit
  have := g.bit
  omega

theorem scale (k : ℕ) (hk : 6≤k) (hv : k%4=2) {N : ℕ} (hn : k≤N) :
    ∃ j : ℕ, (k+2)*2^j-2≤N ∧ N≤2*((k+2)*2^j-2)+1 ∧ ((k+2)*2^j-2)%4=2 := by
  let j := Nat.log 2 ((N+2)/(k+2))
  have hp : 0<(N+2)/(k+2) := Nat.div_pos (by omega) (by omega)
  have h1 : 2^j≤(N+2)/(k+2) := Nat.pow_log_le_self _ hp.ne'
  have h2 : (N+2)/(k+2)<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h3 := (Nat.le_div_iff_mul_le (by omega : 0<k+2)).mp h1
  have h4 := (Nat.div_lt_iff_lt_mul (by omega : 0<k+2)).mp h2
  have h5 := Nat.le_mul_of_pos_right (k+2) (show 0<2^j by positivity)
  rw [mul_comm] at h3
  rw [pow_succ,mul_comm _ (k+2),←mul_assoc] at h4
  have h6 := dvd_mul_of_dvd_left (by omega : 4∣k+2) (2^j)
  exact ⟨j,by omega,by omega,by omega⟩

end Overlap

namespace Overlap

theorem encode_word {L X : ℕ} (hp : 0<L) (hl : 3^(L-1)≤X) (hu : X<3^L)
    (hd : ∀ i, X/3^i%3≤1) :
    ∃ w : List ℕ, w.length=L ∧ w.getLast?=some 1 ∧ (∀ d∈w,d≤1) ∧ Nat.ofDigits 3 w=X := by
  induction L generalizing X with
  | zero => omega
  | succ L ih =>
    have hx := hd 0
    rw [pow_zero,Nat.div_one] at hx
    rw [Nat.add_sub_cancel] at hl
    rw [pow_succ] at hu
    rcases Nat.eq_zero_or_pos L with hz|hz
    · subst L
      have he : X=1 := by omega
      exact ⟨[1],rfl,rfl,by simp,by simp [he,Nat.ofDigits]⟩
    have hs : 3^(L-1)≤X/3 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
      rwa [←pow_succ,Nat.sub_add_cancel hz]
    have hc (i : ℕ) : X/3/3^i%3≤1 := by
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact hd _
    obtain ⟨w,hw,hg,ha,he⟩ := ih hz hs (by omega) hc
    refine ⟨X%3::w,by simp [hw],?_,?_,?_⟩
    · cases w with
      | nil => simp at hg
      | cons b w => simpa using hg
    · intro d h
      rcases List.mem_cons.mp h with rfl|h
      · exact hx
      · exact ha d h
    · rw [Nat.ofDigits_cons,he,Nat.mod_add_div]

theorem inputs {w : List ℕ} (hd : ∀ d∈w,d≤1) :
    2*Nat.ofDigits 3 (w.map (·+1))+1=2*Nat.ofDigits 3 w+3^w.length ∧
    2*Nat.ofDigits 3 w<3^w.length ∧ ∀ i, Nat.ofDigits 3 w/3^i%3≤1 := by
  induction w with
  | nil => simp [Nat.ofDigits]
  | cons a w ih =>
    obtain ⟨he,hs,hc⟩ := ih (fun i hi => hd i (by simp [hi]))
    have ha := hd a (by simp)
    rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
    refine ⟨by omega,by omega,?_⟩
    intro i
    cases i with
    | zero => rw [pow_zero,Nat.div_one];omega
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
        Nat.div_eq_of_lt (by omega : a<3),zero_add]
      exact hc i

theorem inc_digits {w : List ℕ} (hw : ∀ d ∈ w, d ≤ 1) :
    ∀ i < w.length, 1 ≤ Nat.ofDigits 3 (w.map (· + 1)) / 3 ^ i % 3 := by
  induction w with
  | nil => intro i hi; simp at hi
  | cons d ws ih =>
    intro i hi
    have hd : d ≤ 1 := hw d (by simp)
    have hws : ∀ x ∈ ws, x ≤ 1 := fun x hx => hw x (by simp [hx])
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, List.map_cons, Nat.ofDigits_cons, Nat.add_mul_mod_self_left]
      rw [Nat.mod_eq_of_lt (by omega : d + 1 < 3)]
      omega
    | succ i =>
      simp only [List.length_cons] at hi
      rw [pow_succ', ← Nat.div_div_eq_div_mul, List.map_cons, Nat.ofDigits_cons,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt (by omega : d + 1 < 3), zero_add]
      exact ih hws i (by omega)


theorem word_read {k x y : ℕ} {w : List ℕ} (hk : k%4=2)
    (hb : 6≤w.length) (hl : k≤w.length) (hu : w.length≤2*k+1)
    (ht : w.getLast?=some 1) (hd : ∀ d∈w,d≤1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2) :
    let D := Nat.ofDigits 3 w%3^k
    root k D=y ∧ len k D=w.length ∧ source k D=x := by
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
  have hh := top w ht
  have hc := inputs hd
  rw [hx] at hh
  rw [hx,hy] at hc

  let n := w.length/2
  let e := w.length%2
  have hn : 2*n+e=w.length := Nat.div_add_mod _ _
  have h : Win n e x y := by
    refine ⟨by unfold n;omega,by unfold e;omega,?_,?_,?_⟩ <;> rw [hn] <;> omega
  have hg := inc_digits hd
  rw [hy] at hg
  have h0 : e=0 → ∀ i<2*n,1≤y^2/3^i%3 := by
    intro he i hi
    exact hg i (by omega)
  rw [hx,←hn]
  exact read h h0 hk (by omega) (by omega)

def Check (k D : ℕ) : Prop :=
  let L := len k D
  let x := source k D
  let y := root k D
  6≤L ∧ k≤L ∧ L≤2*k+1 ∧ 2*y^2+1=2*x^2+3^L ∧
  3^(L-1)≤x^2 ∧ y^2<3^L ∧ x^2%3^k=D ∧
  ∀ i : Fin L, x^2/3^i.val%3≤1

instance (k D : ℕ) : Decidable (Check k D) := by unfold Check;infer_instance

def accepts (k D : ℕ) : Bool := decide (Check k D)

theorem words_iff {k D : ℕ} (hk : k%4=2) : accepts k D=true ↔
    ∃ w : List ℕ, 6≤w.length ∧ k≤w.length ∧ w.length≤2*k+1 ∧ w.getLast?=some 1 ∧
      (∀ d∈w,d≤1) ∧ Nat.ofDigits 3 w%3^k=D ∧ IsSquare (Nat.ofDigits 3 w) ∧
      IsSquare (Nat.ofDigits 3 (w.map (·+1))) := by

  rw [accepts,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,hl,hu,he,ht,hs,hD,hc⟩
    have hlt : (source k D)^2<3^(len k D) := by omega
    have h0 (i : ℕ) : (source k D)^2/3^i%3≤1 := by
      by_cases hi : i < len k D
      · exact hc ⟨i,hi⟩
      rw [Nat.div_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))]
      decide
    obtain ⟨w,hw,htop,hd,hx⟩ := encode_word (by omega : 0 < len k D) ht hlt h0
    have hy := (inputs hd).1
    rw [hx,hw] at hy
    refine ⟨w,by omega,by omega,by omega,htop,hd,by rwa [hx],⟨source k D,?_⟩,⟨root k D,?_⟩⟩
    · rw [hx,sq]
    · rw [←sq];omega
  · rintro ⟨w,hb,hl,hu,ht,hd,rfl,⟨x,hx⟩,⟨y,hy⟩⟩
    rw [←sq] at hx hy
    have hh := word_read hk hb hl hu ht hd hx hy
    have hv := inputs hd
    rw [hx,hy] at hv
    have hpos := List.length_pos_iff.mp (show 0<w.length by omega)
    have htop : w.getLast hpos≠0 := by
      have he := List.getLast?_eq_some_getLast hpos
      rw [ht] at he
      have := Option.some.inj he
      omega
    have hpow := Nat.pow_length_le_mul_ofDigits (b:=1) hpos htop
    rw [hx] at hpow
    change 3^w.length≤3*x^2 at hpow
    have hq : 3^w.length=3^(w.length-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤w.length)]
    dsimp only at hh
    unfold Check
    dsimp only
    rw [hh.1,hh.2.1,hh.2.2,hx]
    exact ⟨hb,hl,hu,hv.1,by omega,by omega,rfl,fun i => hv.2.2 i⟩

def codes : ℕ → List ℕ
  | 0 => [0]
  | s+1 => (codes s).map (fun x => 3*x) ++ (codes s).map (fun x => 3*x+1)

theorem code_count (s : ℕ) : (codes s).length=2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [codes,List.length_append,List.length_map,List.length_map,ih,pow_succ]
    omega

theorem covers {X : ℕ} (h : ∀ i, X/3^i%3≤1) (s : ℕ) : X%3^s∈codes s := by
  induction s generalizing X with
  | zero => simp [codes,Nat.mod_one]
  | succ s ih =>
    have hc : ∀ i, X/3/3^i%3≤1 := by
      intro i
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact h _
    have hu := ih hc
    have hh := Nat.mod_add_div (X%(3*3^s)) 3
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hh
    have hf := h 0
    rw [pow_zero,Nat.div_one] at hf
    rw [pow_succ',codes,List.mem_append,List.mem_map,List.mem_map]
    rcases (by omega : X%3=0 ∨ X%3=1) with hz|hz
    · exact .inl ⟨_,hu,by omega⟩
    · exact .inr ⟨_,hu,by omega⟩

/-- d fixes any r low trits. The number of trials is exactly 2^s
before short-circuiting, irrespective of the number of possible lengths. -/
def sweep (r s d : ℕ) :=
  (codes s).any fun z => accepts (r+s) (d+3^r*z)

theorem sweep_iff {r s d : ℕ} (hk : (r+s)%4=2) (hd : d<3^r) :
    sweep r s d=true ↔
      ∃ w : List ℕ, 6≤w.length ∧ r+s≤w.length ∧ w.length≤2*(r+s)+1 ∧ w.getLast?=some 1 ∧
      (∀ a∈w,a≤1) ∧ Nat.ofDigits 3 w%3^r=d ∧ IsSquare (Nat.ofDigits 3 w) ∧
      IsSquare (Nat.ofDigits 3 (w.map (·+1))) := by
  rw [sweep,List.any_eq_true]
  constructor
  · rintro ⟨z,_,ha⟩
    obtain ⟨w,h1,h2,h3,h4,h5,h6,h7,h8⟩ := (words_iff hk).mp ha
    refine ⟨w,h1,h2,h3,h4,h5,?_,h7,h8⟩
    have ht := congrArg (fun x => x%3^r) h6
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega : r ≤ r+s)),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd] at ht
    exact ht
  · rintro ⟨w,h1,h2,h3,h4,h5,h6,h7,h8⟩
    let X := Nat.ofDigits 3 w
    have hc : ∀ i, X/3^r/3^i%3≤1 := by
      intro i
      rw [Nat.div_div_eq_div_mul,←pow_add]
      exact (inputs h5).2.2 _
    refine ⟨_,covers hc s,(words_iff hk).mpr ⟨w,h1,h2,h3,h4,h5,?_,h7,h8⟩⟩
    have ht := Nat.mod_add_div (X%(3^r*3^s)) (3^r)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,←pow_add] at ht
    rw [←h6]
    exact ht.symm

theorem all_lengths (k : ℕ) (hk : (2+k)%4=2) :
    sweep 2 k 0=true ↔
      ∃ w : List ℕ, 6≤w.length ∧ 2+k≤w.length ∧ w.length≤2*(2+k)+1 ∧ w.getLast?=some 1 ∧
      (∀ a∈w,a≤1) ∧ IsSquare (Nat.ofDigits 3 w) ∧ IsSquare (Nat.ofDigits 3 (w.map (·+1))) := by
  rw [sweep_iff hk (by decide : 0<3^2)]
  constructor
  · rintro ⟨w,h1,h2,h3,h4,h5,_,h6,h7⟩
    exact ⟨w,h1,h2,h3,h4,h5,h6,h7⟩
  rintro ⟨w,h1,h2,h3,h4,h5,⟨x,hx⟩,⟨y,hy⟩⟩
  refine ⟨w,h1,h2,h3,h4,h5,?_,⟨x,hx⟩,⟨y,hy⟩⟩
  rw [←sq] at hx hy
  have he := (inputs h5).1
  rw [hx,hy] at he
  have sq3 (t : ℕ) : t^2%3=0 ∨ t^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : t%3=0 ∨ t%3=1 ∨ t%3=2) with h|h|h <;> rw [h] <;> decide
  have := sq3 x
  have := sq3 y
  have hl : 3∣3^w.length := dvd_pow_self _ (by omega)
  have hd : 3∣x := Nat.prime_three.dvd_of_dvd_pow (by omega : 3∣x^2)
  rw [hx]
  exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd hd 2)

def statement : Prop :=
  ¬∃ m : ℕ, 0 < m ∧ IsSquare m ∧ 2∉Nat.digits 3 m ∧
    IsSquare (Nat.ofDigits 3 ((Nat.digits 3 m).map (fun d => d+1)))

theorem short :
    ∀ n : Fin 6, ∀ x y : Fin 16,
      0<n.val → 3^(n.val-1)≤x.val^2 → y.val^2<3^n.val →
      2*y.val^2+1≠2*x.val^2+3^n.val := by decide +kernel

theorem positive {w : List ℕ} (ht : w.getLast?=some 1) :
    0<Nat.ofDigits 3 w := by
  obtain ⟨v,rfl⟩ := List.getLast?_eq_some_iff.mp ht
  rw [Nat.ofDigits_append,Nat.ofDigits_singleton]
  positivity

theorem word_to_nat {w : List ℕ} (ht : w.getLast?=some 1) (hd : ∀ a∈w,a≤1)
    (hx : IsSquare (Nat.ofDigits 3 w)) (hy : IsSquare (Nat.ofDigits 3 (w.map (·+1)))) :
    ¬statement := by
  have he : Nat.digits 3 (Nat.ofDigits 3 w)=w := by
    apply Nat.digits_ofDigits 3 (by decide)
    · intro d hm;have := hd d hm;omega
    · intro hn
      have := List.getLast?_eq_some_getLast hn
      rw [ht] at this
      have := Option.some.inj this
      omega
  intro h
  apply h
  refine ⟨_,positive ht,hx,?_,?_⟩
  · rw [he]
    exact fun hm => (by have := hd 2 hm;omega)
  · rw [he]
    exact hy

theorem nat_to_word {m : ℕ} (hp : 0 < m) (hx : IsSquare m) (hd : 2∉Nat.digits 3 m)
    (hy : IsSquare (Nat.ofDigits 3 ((Nat.digits 3 m).map (·+1)))) :
    6≤(Nat.digits 3 m).length ∧ (Nat.digits 3 m).getLast?=some 1 ∧
      (∀ d∈Nat.digits 3 m,d≤1) ∧ IsSquare (Nat.ofDigits 3 (Nat.digits 3 m)) := by
  let w := Nat.digits 3 m
  have hn : w≠[] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne'
  have ht : w.getLast hn ≠ 0 := Nat.getLast_digit_ne_zero 3 hp.ne'
  have h1 (d : ℕ) (hm : d∈w) : d≤1 := by
    have hh := Nat.digits_lt_base (by decide : 1<3) (show d∈Nat.digits 3 m from hm)
    by_contra! hh'
    exact hd ((show d=2 by omega) ▸ hm)
  have he := h1 _ (List.getLast_mem hn)
  have ht' : w.getLast?=some 1 := by
    rw [List.getLast?_eq_some_getLast hn]
    congr 1
    omega
  have h2 : IsSquare (Nat.ofDigits 3 w) := by unfold w; rwa [Nat.ofDigits_digits]
  refine ⟨?_,ht',h1,h2⟩
  obtain ⟨x,hx⟩ := h2
  obtain ⟨y,hy⟩ := hy
  change Nat.ofDigits 3 (w.map (·+1))=y*y at hy
  rw [←sq] at hx hy
  obtain ⟨hs,hu,_⟩ := inputs h1
  rw [hx,hy] at hs
  rw [hx] at hu
  have hl : 3^(w.length-1)≤x^2 := by
    have h := Nat.pow_length_le_mul_ofDigits (b:=1) hn ht
    rw [hx] at h
    change 3^w.length≤3*x^2 at h
    have hw := List.length_pos_iff.mpr hn
    have he : 3^w.length=3^(w.length-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel hw]
    omega
  change 6≤w.length
  by_contra! hh
  have hb := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show w.length≤5 by omega)
  have h3 : x<16 := by nlinarith
  have h4 : y<16 := by nlinarith
  exact short ⟨w.length,hh⟩ ⟨x,h3⟩ ⟨y,h4⟩ (List.length_pos_iff.mpr hn) hl
    (show y^2<3^w.length by omega) hs

/-- No parity, primitivity, trailing zero or return hypothesis remains. -/

theorem widths (j : ℕ) : (2+(8*2^j-4))%4=2 := by
  have h : 0<(2:ℕ)^j := by positivity
  omega

theorem main : statement ↔ ∀ j : ℕ, sweep 2 (8*2^j-4) 0=false := by
  constructor
  · intro h j
    cases he : sweep 2 (8*2^j-4) 0 with
    | false => rfl
    | true =>
      obtain ⟨w,_,_,_,ht,hd,hx,hy⟩ := (all_lengths _ (widths j)).mp he
      exact (word_to_nat ht hd hx hy h).elim
  · intro h
    rintro ⟨m,hp,hx,hd,hy⟩
    obtain ⟨hl,ht,hb,hx'⟩ := nat_to_word hp hx hd hy
    obtain ⟨j,h1,h2,_⟩ := scale 6 le_rfl (by decide) hl
    have hv : 0<(2:ℕ)^j := by positivity
    have he := (all_lengths _ (widths j)).mpr
      ⟨Nat.digits 3 m,hl,by omega,by omega,ht,hb,hx',hy⟩
    rw [h] at he
    contradiction

end Overlap

namespace Overlap

-- These exercise the two sign decisions where an upper endpoint
-- conflicts with a possible smaller length.
example : pick 6 71=71 ∧ pick 6 74=74 ∧ pick 6 66=663 := by
  decide +kernel
example : pick 6 229=1229 ∧ pick 6 228=228 ∧ pick 6 310=419 := by
  decide +kernel
-- Same even endpoint and one-trit extension in a real arithmetic window.
example : Win 8 0 4611 6541 := by constructor <;> decide
example : root 10 (4611^2%3^10)=6541 := by decide +kernel

end Overlap

#print axioms Overlap.Win
#print axioms Overlap.lo_even
#print axioms Overlap.lo_odd
#print axioms Overlap.oriented
#print axioms Overlap.forbidden
#print axioms Overlap.even_forbidden
#print axioms Overlap.huge
#print axioms Overlap.OddZones
#print axioms Overlap.zone
#print axioms Overlap.zones_unique
#print axioms Overlap.directed
#print axioms Overlap.unique
#print axioms Overlap.sq8
#print axioms Overlap.even_pow16
#print axioms Overlap.plus_one_pow32
#print axioms Overlap.odd_sign
#print axioms Overlap.even_sign
#print axioms Overlap.previous_even
#print axioms Overlap.reflected
#print axioms Overlap.cube
#print axioms Overlap.inverse
#print axioms Overlap.orient
#print axioms Overlap.orient_low
#print axioms Overlap.orient_mid
#print axioms Overlap.orient_top
#print axioms Overlap.residue
#print axioms Overlap.actual
#print axioms Overlap.unsigned
#print axioms Overlap.near
#print axioms Overlap.pick
#print axioms Overlap.pick_odd
#print axioms Overlap.pick_even
#print axioms Overlap.root
#print axioms Overlap.len
#print axioms Overlap.source
#print axioms Overlap.read
#print axioms Overlap.together
#print axioms Overlap.scale
#print axioms Overlap.encode_word
#print axioms Overlap.inputs
#print axioms Overlap.inc_digits
#print axioms Overlap.word_read
#print axioms Overlap.Check
#print axioms Overlap.accepts
#print axioms Overlap.words_iff
#print axioms Overlap.codes
#print axioms Overlap.code_count
#print axioms Overlap.covers
#print axioms Overlap.sweep
#print axioms Overlap.sweep_iff
#print axioms Overlap.all_lengths
#print axioms Overlap.statement
#print axioms Overlap.short
#print axioms Overlap.positive
#print axioms Overlap.word_to_nat
#print axioms Overlap.nat_to_word
#print axioms Overlap.widths
#print axioms Overlap.main
