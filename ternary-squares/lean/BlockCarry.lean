import TernaryWindow

namespace HalfRuns
/-!
Three consecutive blocks from matching one square of a difference-of-squares
factor. T = 3^n, D = y-x, E = y+x for the smaller window.
-/

theorem jet_bounds {D E T : ℤ} (ht : T = 2*D*E+1)
    (hd : 4 ≤ D) (he : 4*D < E) (hf : E ≤ 6*D) :
    0 ≤ (E-D)^2 ∧ (E-D)^2 < 4*T ∧
    0 ≤ 4*D^2-2*E^2+1+7*T ∧ 4*D^2-2*E^2+1+7*T < 4*T ∧
    29*T < 9*(10*D^2+E^2-7) ∧ 10*D^2+E^2-7 < 4*T := by
  have d0 : 0 ≤ D := by omega
  have e0 : 0 ≤ E := by omega
  have d4 : 16 ≤ D^2 := by nlinarith only [hd]
  have h1 := mul_nonneg e0 (sub_nonneg.mpr hf)
  have h2 := mul_nonneg d0 (sub_nonneg.mpr he.le)
  have h3 := mul_nonneg e0 (sub_nonneg.mpr he.le)
  have h4 := mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hf)
  have h5 : 1 ≤ E - 4*D := by omega
  have h6 := mul_le_mul hd h5 (by decide : (0:ℤ) ≤ 1) d0
  have h7 : 1 ≤ (E-4*D)^2 := by nlinarith only [h5]
  have h8 := mul_nonneg d0 e0
  refine ⟨sq_nonneg _,?_,?_,?_,?_,?_⟩
  · linarith only [h1,h2,h8,ht]
  · linarith only [h1,h8,ht,d4]
  · linarith only [h2,h3,ht,d4]
  · linarith only [h6,h7,d4,ht]
  · linarith only [h4,h2,h1,h8,d4,ht]

/-- The parity correction at the third block is either T (even factors)
or 0 (odd factors). The lower bound 5/9 forces a 2 in its top two trits. -/
theorem jet_blocks {D E T : ℤ} (ht : T = 2*D*E+1)
    (hd : 4 ≤ D) (he : 4*D < E) (hf : E ≤ 6*D) (hp : ∃ x : ℤ, E = D+2*x) :
    ∃ a b c : ℤ, 0 ≤ a ∧ a < T ∧ 0 ≤ b ∧ b < T ∧ 5*T < 9*c ∧ c < T ∧
      4*a=(E-D)^2 ∧ 4*b=4*D^2-2*E^2+1+7*T ∧
      ((4*c=10*D^2+E^2-7-T ∧ D%2=0) ∨ (4*c=10*D^2+E^2-7 ∧ D%2=1)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := jet_bounds ht hd he hf
  obtain ⟨x,hx⟩ := hp
  let a := x^2
  let b := 4*D^2+5*D*x-2*x^2+2
  have ha : 4*a=(E-D)^2 := by dsimp [a]; rw [hx]; ring
  have hb : 4*b=4*D^2-2*E^2+1+7*T := by dsimp [b]; rw [ht,hx]; ring
  by_cases h : D%2=0
  · let c := 9*(D/2)^2+x^2-2
    have hc : 4*c=10*D^2+E^2-7-T := by
      dsimp [c]
      rw [ht,hx]
      have hr : D = 2*(D/2) := by omega
      linear_combination -9*(D+2*(D/2))*hr
    exact ⟨a,b,c,by omega,by omega,by omega,by omega,by omega,by omega,ha,hb,.inl ⟨hc,h⟩⟩
  · let c := 11*(D/2)^2+11*(D/2)+1+D*x+x^2
    have hc : 4*c=10*D^2+E^2-7 := by
      dsimp [c]
      rw [hx]
      have hr : D = 2*(D/2)+1 := by omega
      linear_combination -11*(D+2*(D/2)+1)*hr
    exact ⟨a,b,c,by omega,by omega,by omega,by omega,by omega,by omega,ha,hb,.inr ⟨hc,by omega⟩⟩

theorem jet_inverse {D E T : ℤ} (ht : T=2*D*E+1) :
    4*(D^2*(1+4*T+10*T^2))*(E^2*(1-T)^2) ≡ 1 [ZMOD T^3] := by
  have h0 : 2*D*E=T-1 := by omega
  have he : 4*(D^2*(1+4*T+10*T^2))*(E^2*(1-T)^2) =
      (2*D*E)^2*(1+4*T+10*T^2)*(1-T)^2 := by ring
  rw [he,h0]
  exact Int.modEq_iff_dvd.mpr ⟨20-45*T+36*T^2-10*T^3,by ring⟩

/-- One factor square suffices. The other one is forced via the true product. -/
theorem jet_pair {D E T U V : ℤ} (ht : T=2*D*E+1)
    (hp : 2*U*V ≡ -1 [ZMOD T^3]) (hv : V^2 ≡ E^2*(1-T)^2 [ZMOD T^3]) :
    U^2 ≡ D^2*(1+4*T+10*T^2) [ZMOD T^3] := by
  let A := D^2*(1+4*T+10*T^2)
  have h1 : 4*A*V^2 ≡ 1 [ZMOD T^3] := (hv.mul_left (4*A)).trans (jet_inverse ht)
  have h2 : 4*U^2*V^2 ≡ 1 [ZMOD T^3] := by
    rw [show 4*U^2*V^2=(2*U*V)^2 by ring]
    simpa using hp.pow 2
  have h3 := (h1.mul_left (U^2)).symm
  have h4 := h2.mul_left A
  rw [mul_one,show U^2*(4*A*V^2) = A*(4*U^2*V^2) by ring] at h3
  rw [mul_one] at h4
  exact h3.trans h4

theorem jet_square {D E T U V X : ℤ} (ht : T=2*D*E+1)
    (hp : 2*U*V ≡ -1 [ZMOD T^3]) (hv : V^2 ≡ E^2*(1-T)^2 [ZMOD T^3])
    (hx : 4*X=(V-U)^2) :
    4*X ≡ (E-D)^2 + T*(4*D^2-2*E^2+1+7*T) + T^2*(10*D^2+E^2-7) [ZMOD T^3] := by
  have hh := ((jet_pair ht hp hv).add hv).sub hp
  rw [hx,show (V-U)^2=U^2+V^2-2*U*V by ring]
  refine hh.trans ?_
  apply Int.modEq_iff_dvd.mpr
  refine ⟨0,?_⟩
  linear_combination ht

theorem jet_value {D E T U V X a b c : ℤ} (ht : T=2*D*E+1)
    (hp : 2*U*V ≡ -1 [ZMOD T^3]) (hv : V^2 ≡ E^2*(1-T)^2 [ZMOD T^3])
    (hx : 4*X=(V-U)^2) (ha : 4*a=(E-D)^2) (hb : 4*b=4*D^2-2*E^2+1+7*T)
    (hc : (4*c=10*D^2+E^2-7-T ∧ D%2=0) ∨ (4*c=10*D^2+E^2-7 ∧ D%2=1)) :
    X ≡ a+T*b+T^2*c [ZMOD T^3] := by
  have hj := jet_square ht hp hv hx
  have hv4 : 4*X ≡ 4*(a+T*b+T^2*c) [ZMOD T^3] := by
    refine hj.trans ?_
    rw [show 4*(a+T*b+T^2*c)=4*a+T*(4*b)+T^2*(4*c) by ring,ha,hb]
    rcases hc with ⟨he,_⟩|⟨he,_⟩
    · rw [he]
      exact Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
    · rw [he]
  have hto : T^3 = 2*((D*E)*(T^2+T+1))+1 := by
    linear_combination (T^2+T+1)*ht
  obtain ⟨z,hz⟩ := hv4.dvd
  let f := a+T*b+T^2*c-X
  have h4 : 4*f=T^3*z := by dsimp [f]; linear_combination hz
  let m := D*E*(T^2+T+1)
  have h5 : T^3=2*m+1 := hto
  apply Int.modEq_iff_dvd.mpr
  change T^3 ∣ f
  refine ⟨(1-2*m)*f+m^2*z,?_⟩
  linear_combination (2*m-1)*f*h5 + m^2*h4

theorem third_fraction {D E T U V X : ℤ} (ht : T = 2*D*E+1)
    (hd : 4 ≤ D) (he : 4*D < E) (hf : E ≤ 6*D) (heq : ∃ x : ℤ, E = D+2*x)
    (hp : 2*U*V ≡ -1 [ZMOD T^3]) (hv : V^2 ≡ E^2*(1-T)^2 [ZMOD T^3])
    (hx : 4*X=(V-U)^2) :
    5*T^3 < 9*(X % (T^3)) ∧ (D%2=1 → 3*T^3 < 4*(X%(T^3))) := by
  have ht0 : 0 < T := by
    rw [ht]
    have : 0 < E := by omega
    have : 0 < D := by omega
    positivity
  obtain ⟨a,b,c,ha,ha',hb,hb',hc,hc',h1,h2,h3⟩ := jet_blocks ht hd he hf heq
  have h4 := jet_value ht hp hv hx h1 h2 h3
  have h5 : 0 < c := by omega
  have h6 : 0 ≤ a+T*b+T^2*c := by positivity
  have h7 : a+T*b+T^2*c < T^3 := by
    have ha1 := mul_le_mul_of_nonneg_left (show b ≤ T-1 by omega) ht0.le
    have hc1 := mul_le_mul_of_nonneg_left (show c ≤ T-1 by omega) (sq_nonneg T)
    linarith only [ha',ha1,hc1]
  have hm : X % (T^3) = a+T*b+T^2*c :=
    Eq.trans h4 (Int.emod_eq_of_lt h6 h7)
  rw [hm]
  have hb1 := mul_nonneg ht0.le hb
  have hpos : 0 < T^2 := by positivity
  constructor
  · have hu := mul_lt_mul_of_pos_left hc hpos
    linarith only [ha,hb1,hu]
  · intro hod
    have hq := (jet_bounds ht hd he hf).2.2.2.2.1
    have hk : 3*T < 4*c := by omega
    have hu := mul_lt_mul_of_pos_left hk hpos
    linarith only [ha,hb1,hu]

theorem two_digit_site {X k : ℕ} (hh : 5*3^(k+2)<9*(X%3^(k+2))) :
    X/3^k%3=2 ∨ X/3^(k+1)%3=2 := by
  have ht := Nat.mod_add_div (X % (3^k * 9)) (3^k)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at ht
  have hp : 3^(k+2) = 3^k * 9 := by rw [pow_add]; rfl
  rw [hp] at hh
  have hs := Nat.mod_lt X (show 0 < 3^k by positivity)
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  by_contra! hn
  have hb : X / 3^k % 9 ≤ 4 := by omega
  have := Nat.mul_le_mul_left (3^k) hb
  omega

theorem one_digit_site {X k : ℕ} (hh : 3*3^(k+1)<4*(X%3^(k+1))) :
    X/3^k%3=2 := by
  rw [pow_succ] at hh
  have ht := Nat.mod_add_div (X % (3^k * 3)) (3^k)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at ht
  have hs := Nat.mod_lt X (show 0 < 3^k by positivity)
  by_contra! hn
  have hb : X / 3^k % 3 ≤ 1 := by omega
  have := Nat.mul_le_mul_left (3^k) hb
  omega

/-- This uses only a single squared-factor congruence for the larger window.
It does not assume any legality, order, or repetition in the smaller window. -/
theorem embedded_site {n D E U V X : ℕ} (hn : 1 ≤ n)
    (ht : 3^n = 2*D*E+1) (hd : 4 ≤ D) (he : 4*D < E) (hf : E ≤ 6*D)
    (heq : ∃ x : ℕ, E = D+2*x)
    (hp : 2*(U:ℤ)*V ≡ -1 [ZMOD 3^(3*n)])
    (hv : (V:ℤ)^2 ≡ (E:ℤ)^2*(1-3^n)^2 [ZMOD 3^(3*n)])
    (hx : 4*(X:ℤ)=((V:ℤ)-U)^2) :
    (X/3^(3*n-2)%3=2 ∨ X/3^(3*n-1)%3=2) ∧ (D%2=1 → X/3^(3*n-1)%3=2) := by
  have hpow : (3:ℤ)^(3*n)=((3:ℤ)^n)^3 := by rw [mul_comm 3 n,pow_mul]
  rw [hpow] at hp hv
  obtain ⟨x,hx'⟩ := heq
  have h := third_fraction (D:=(D:ℤ)) (E:=(E:ℤ)) (by exact_mod_cast ht) (by omega)
    (by omega) (by omega) ⟨x,by exact_mod_cast hx'⟩ hp hv hx
  rw [← hpow] at h
  constructor
  · have hh : 5*3^(3*n)<9*(X%3^(3*n)) := by exact_mod_cast h.1
    have ha := two_digit_site (X:=X) (k:=3*n-2) (by rwa [show 3*n-2+2=3*n by omega])
    rwa [show 3*n-2+1=3*n-1 by omega] at ha
  · intro ho
    have hh : 3*3^(3*n)<4*(X%3^(3*n)) := by exact_mod_cast h.2 (by omega)
    apply one_digit_site
    rwa [show 3*n-1+1=3*n by omega]

theorem window_embedded {n D E L x y : ℕ} (hn : 1 ≤ n)
    (ht : 3^n = 2*D*E+1) (hd : 4 ≤ D) (he : 4*D < E) (hf : E ≤ 6*D)
    (heq : ∃ u : ℕ, E = D+2*u) (hl : 3*n ≤ L) (hw : SFAWindow L x y)
    (hv : ((y:ℤ)+x)^2 ≡ (E:ℤ)^2*(1-3^n)^2 [ZMOD 3^(3*n)]) :
    SFAFirst L (x^2) ∧ (x^2/3^(3*n-2)%3=2 ∨ x^2/3^(3*n-1)%3=2) ∧
      (D%2=1 → x^2/3^(3*n-1)%3=2) := by
  have hew : 2*(y:ℤ)^2+1=2*(x:ℤ)^2+3^L := by exact_mod_cast hw.1
  have hxy : x ≤ y := by
    have h3 : 1 ≤ (3:ℤ)^L := by
      have : 0 < (3:ℤ)^L := by positivity
      omega
    by_contra! hn'
    have hxy' : (y:ℤ)<x := by omega
    nlinarith only [hxy',hew,h3,Int.natCast_nonneg y]
  let U := y-x
  let V := y+x
  have hu : (U:ℤ)=(y:ℤ)-x := Int.ofNat_sub hxy
  have hv' : (V:ℤ)=(y:ℤ)+x := by simp [V]
  have hp : 2*(U:ℤ)*V ≡ -1 [ZMOD 3^(3*n)] := by
    rw [hu,hv']
    apply Int.modEq_iff_dvd.mpr
    rw [show -1-2*((y:ℤ)-x)*(y+x) = -(3^L) by linear_combination -hew]
    exact dvd_neg.mpr (pow_dvd_pow 3 hl)
  have hx : 4*((x^2:ℕ):ℤ)=((V:ℤ)-U)^2 := by rw [hu,hv']; push_cast; ring
  have ha := embedded_site hn ht hd he hf heq hp (by rw [hv']; exact hv) hx
  refine ⟨window_first hw ?_,ha⟩
  intro hm
  rcases ha.1 with h|h
  · have := mirror_iff.mp hm (3*n-2) (by omega)
    omega
  · have := mirror_iff.mp hm (3*n-1) (by omega)
    omega

/-!
A two-block condition for the other orientation.  Its extra precision
comes from divisibility of the slope and low root, without a third input block.
-/

theorem cancel_four {M f : ℤ} (ho : ∃ m : ℤ, M=2*m+1) (hd : M ∣ 4*f) :
    M ∣ f := by
  obtain ⟨m,hm⟩ := ho
  obtain ⟨z,hz⟩ := hd
  refine ⟨(1-2*m)*f+m^2*z,?_⟩
  linear_combination (2*m-1)*f*hm + m^2*hz

theorem slope_square {T q X a b : ℤ}
    (ho : ∃ m : ℤ, q*T^2=2*m+1) (hqt : q ∣ T) (hqa : q ∣ a) (hqb : q ∣ b^2)
    (hx : 2*X ≡ 2*a+b*T [ZMOD T^2]) :
    X^2 ≡ a^2+a*b*T [ZMOD q*T^2] := by
  obtain ⟨k,hk⟩ := hx.symm.dvd
  have he : 2*X=2*a+b*T+T^2*k := by omega
  have hz : 4*X^2-4*(a^2+a*b*T) = T^2*(b^2+4*a*k+T*(2*b*k+T*k^2)) := by
    linear_combination (2*X+(2*a+b*T+T^2*k))*he
  have h1 : q ∣ b^2+4*a*k+T*(2*b*k+T*k^2) :=
    dvd_add (dvd_add hqb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqa _) _))
      (dvd_mul_of_dvd_left hqt _)
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply cancel_four ho
  rw [mul_sub,hz,mul_comm q]
  exact mul_dvd_mul (dvd_refl _) h1

theorem slope_forbidden {n r X a b : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    (ha : 3^r ∣ a) (hb : 3^r ∣ b^2) (hsmall : a^2 < 3^n)
    (hlo : 5*3^r*3^n < 9*a*b) (hhi : a*b < 3^r*3^n)
    (hx : 2*(X:ℤ) ≡ 2*(a:ℤ)+b*3^n [ZMOD 3^(2*n)]) :
    X^2/3^(2*n+r-2)%3=2 ∨ X^2/3^(2*n+r-1)%3=2 := by
  have ht : (3:ℤ)^(2*n) = ((3:ℤ)^n)^2 := by rw [mul_comm 2 n,pow_mul]
  rw [ht] at hx
  have he : (3:ℤ)^r * (3^n)^2 = 3^(2*n+r) := by rw [mul_comm,← ht,← pow_add]
  have h1 := slope_square (q:=(3:ℤ)^r) (by rw [he]; exact three_pow_odd _)
    (pow_dvd_pow 3 hr) (by exact_mod_cast ha) (by exact_mod_cast hb) hx
  rw [he] at h1
  have hd : (3:ℕ)^(2*n+r) = 3^r*3^n*3^n := by
    rw [← pow_add,← pow_add,show r+n+n=2*n+r by omega]
  have h2 := Nat.mul_le_mul_right (3^n) hhi
  have h3 := Nat.mul_lt_mul_of_pos_right hlo (show 0<3^n by positivity)
  have h4 : a^2+a*b*3^n < 3^(2*n+r) := by
    rw [hd]
    nlinarith only [h2,hsmall]
  have hm : X^2 % 3^(2*n+r) = (a^2+a*b*3^n) % 3^(2*n+r) := by
    change X^2 ≡ a^2+a*b*3^n [MOD 3^(2*n+r)]
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact h1
  rw [Nat.mod_eq_of_lt h4] at hm
  have h5 : 5*3^(2*n+r)<9*(X^2%3^(2*n+r)) := by
    rw [hm,hd]
    nlinarith only [h3,Nat.zero_le (a^2)]
  have hh := two_digit_site (X:=X^2) (k:=2*n+r-2) (by rwa [show 2*n+r-2+2=2*n+r by omega])
  rwa [show 2*n+r-2+1=2*n+r-1 by omega] at hh

/-- These inequalities hold throughout the seed cone, without trit hypotheses. -/
theorem slope_bounds {T D E x : ℕ} (ht : T=2*D*E+1) (hd : 4 ≤ D)
    (he : 4*D < E) (hf : E ≤ 6*D) (hx : E = D+2*x) :
    x^2<T ∧ 5*T<3*x*(2*E+D) ∧ x*(2*E+D)<3*T := by
  have hd' : (4:ℤ) ≤ D := by omega
  have he' : 4*(D:ℤ)<E := by omega
  have hf' : (E:ℤ)≤6*D := by omega
  have ht' : (T:ℤ)=2*(D:ℤ)*E+1 := by exact_mod_cast ht
  have h1 := (jet_bounds ht' hd' he' hf').2.1
  have hx' : (E:ℤ)=(D:ℤ)+2*x := by omega
  have heq : (4:ℤ)*(x:ℤ)*(2*E+D)=4*(E:ℤ)^2-2*(D:ℤ)^2+1-T := by
    linear_combination -(4*(E:ℤ)+2*D)*hx' + ht'
  have h0 : (0:ℤ) ≤ D := by omega
  have h2 := mul_nonneg (show 0 ≤ (E:ℤ)-4*D by omega)
    (show 0 ≤ 12*(E:ℤ)+2*D by omega)
  have h3 := mul_nonneg (show 0 ≤ (E:ℤ) by omega) (show 0 ≤ 6*(D:ℤ)-E by omega)
  have h4 : (16:ℤ) ≤ (D:ℤ)^2 := by nlinarith only [hd']
  refine ⟨?_,?_,?_⟩
  · rw [hx'] at h1
    exact_mod_cast (show (x:ℤ)^2 < T by linarith only [h1])
  · exact_mod_cast (show 5*(T:ℤ) < 3*(x:ℤ)*(2*E+D) by linarith only [heq,ht',h2,h4])
  · have h5 := mul_nonneg h0 (show 0 ≤ (E:ℤ) by omega)
    exact_mod_cast (show (x:ℤ)*(2*E+D)<3*(T:ℤ) by linarith only [heq,ht',h3,h4,h5])

theorem swap_congruence {T D E U V : ℤ} (ht : T=2*D*E+1)
    (hp : 2*U*V ≡ -1 [ZMOD T^2]) (hu : U ≡ D*(1-T) [ZMOD T^2]) :
    V-U ≡ E-D+(2*E+D)*T [ZMOD T^2] := by
  let A := E*(1+2*T)
  have h1 : 2*U*A ≡ -1 [ZMOD T^2] := by
    refine ((hu.mul_left 2).mul_right A).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2*T-3,?_⟩
    dsimp [A]
    linear_combination (1-T)*(1+2*T)*ht
  have h2 := (h1.mul_right V).symm
  have h3 := hp.mul_right A
  rw [show 2*U*A*V=2*U*V*A by ring] at h2
  have hv := (h2.trans h3).mul_left (-1)
  rw [show -1*(-1*V)=V by ring,show -1*(-1*A)=A by ring] at hv
  rw [show E-D+(2*E+D)*T = A-D*(1-T) by dsimp [A]; ring]
  exact hv.sub hu

theorem swap_site {n D E U V x z : ℕ} (hn : 1 ≤ n)
    (ht : 3^n=2*D*E+1) (hd : 4 ≤ D) (he : 4*D<E) (hf : E≤6*D)
    (hx : E=D+2*x) (h3 : 3 ∣ x) (hz : V=U+2*z)
    (hp : 2*(U:ℤ)*V ≡ -1 [ZMOD 3^(2*n)])
    (hu : (U:ℤ) ≡ (D:ℤ)*(1-3^n) [ZMOD 3^(2*n)]) :
    z^2/3^(2*n-1)%3=2 ∨ z^2/3^(2*n)%3=2 := by
  have hpow : (3:ℤ)^(2*n) = ((3:ℤ)^n)^2 := by rw [mul_comm 2 n,pow_mul]
  rw [hpow] at hp hu
  have hj := swap_congruence (E:=(E:ℤ)) (by exact_mod_cast ht) hp hu
  rw [show (V:ℤ)-U=2*z by omega,show (E:ℤ)-D=2*x by omega,← hpow] at hj
  have hb : 3 ∣ 2*E+D := by omega
  obtain ⟨ha,hb1,hb2⟩ := slope_bounds ht hd he hf hx
  have hds : 3^1 ∣ (2*E+D)^2 := by
    rw [pow_one]
    exact hb.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hlow : 5*3^1*3^n < 9*x*(2*E+D) := by linarith only [hb1]
  have hh := slope_forbidden (X:=z) hn hn (show 3^1 ∣ x by simpa using h3) hds ha hlow
    (by simpa using hb2) (by push_cast; exact hj)
  rwa [show 2*n+1-2=2*n-1 by omega,show 2*n+1-1=2*n by omega] at hh

theorem window_swap {n D E x L z y : ℕ} (hn : 1 ≤ n)
    (ht : 3^n=2*D*E+1) (hd : 4 ≤ D) (he : 4*D<E) (hf : E≤6*D)
    (hx : E=D+2*x) (h3 : 3 ∣ x) (hl : 2*n+1≤L) (hw : SFAWindow L z y)
    (hu : (y:ℤ)-z ≡ (D:ℤ)*(1-3^n) [ZMOD 3^(2*n)]) :
    SFAFirst L (z^2) ∧ (z^2/3^(2*n-1)%3=2 ∨ z^2/3^(2*n)%3=2) := by
  have hew : 2*(y:ℤ)^2+1=2*(z:ℤ)^2+3^L := by exact_mod_cast hw.1
  have hzy : z ≤ y := by
    have hle : 0 < (3:ℤ)^L := by positivity
    by_contra! hh
    have hzy' : (y:ℤ)<z := by omega
    nlinarith only [hzy',hew,hle,Int.natCast_nonneg y]
  have hp : 2*((y:ℤ)-z)*(y+z) ≡ -1 [ZMOD 3^(2*n)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -1-2*((y:ℤ)-z)*(y+z) = -(3^L) by linear_combination -hew]
    exact dvd_neg.mpr (pow_dvd_pow 3 (by omega : 2*n≤L))
  have ha := swap_site (U:=y-z) (V:=y+z) (z:=z) hn ht hd he hf hx h3 (by omega)
    (by rw [Int.ofNat_sub hzy,Nat.cast_add]; exact hp)
    (by rw [Int.ofNat_sub hzy]; exact hu)
  refine ⟨window_first hw ?_,ha⟩
  intro hm
  rcases ha with h|h
  · have := mirror_iff.mp hm (2*n-1) (by omega)
    omega
  · have := mirror_iff.mp hm (2*n) (by omega)
    omega

end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.jet_bounds
#print axioms HalfRuns.jet_blocks
#print axioms HalfRuns.jet_inverse
#print axioms HalfRuns.jet_pair
#print axioms HalfRuns.jet_square
#print axioms HalfRuns.jet_value
#print axioms HalfRuns.third_fraction
#print axioms HalfRuns.two_digit_site
#print axioms HalfRuns.one_digit_site
#print axioms HalfRuns.embedded_site
#print axioms HalfRuns.window_embedded
#print axioms HalfRuns.cancel_four
#print axioms HalfRuns.slope_square
#print axioms HalfRuns.slope_forbidden
#print axioms HalfRuns.slope_bounds
#print axioms HalfRuns.swap_congruence
#print axioms HalfRuns.swap_site
#print axioms HalfRuns.window_swap
