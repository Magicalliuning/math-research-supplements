import Blocks
import Separation

/-!
A uniform lower bound on even contiguous deletions in ternary square pairs.
Liuning Peng (@Magicalliuning) with OpenAI Codex.
-/

namespace ShortSplice

theorem zuc_cancel {a b d : ℤ} (h : (a-b)^2=1) (hd : a^2 ∣ (b*d)^2) :
    a ∣ d := by
  have hb := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  have hh := dvd_mul_of_dvd_left (dvd_sub (dvd_mul_right a d) hb) (a-b)
  rwa [show (a*d-b*d)*(a-b)=d by linear_combination d*h] at hh

theorem zuc_parity (z : ℤ) : z^2%4=0 ∨ z^2%4=1 := by
  obtain ⟨k,h⟩ : ∃ k : ℤ, z=2*k ∨ z=2*k+1 := ⟨z/2, by omega⟩
  rcases h with h|h
  · left
    rw [h,show (2*k)^2=k^2*4 by ring,Int.mul_emod_left]
  · right
    rw [h,show (2*k+1)^2=1+(k^2+k)*4 by ring,Int.add_mul_emod_self_right]
    decide

theorem zuc_mixed_zero {a b d e : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (a-b)^2=1)
    (hz : 2*(2*b)^2*d^2-2*(2*a)^2*e^2+(2*a)^2*(2*b)^2=0) : False := by
  have hd : (b*d)^2=a^2*(e^2-2*b^2) := by apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0); linear_combination hz
  have he : (a*e)^2=b^2*(d^2+2*a^2) := by apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0); linear_combination -hz
  obtain ⟨r,hr⟩ := zuc_cancel h (show a^2 ∣ (b*d)^2 from ⟨_,hd⟩)
  obtain ⟨t,ht⟩ := zuc_cancel (show (b-a)^2=1 by linear_combination h)
    (show b^2 ∣ (a*e)^2 from ⟨_,he⟩)
  rw [hr,ht] at hd
  have ht' : t^2=r^2+2 := by
    apply mul_left_cancel₀ (show a^2*b^2 ≠ 0 by positivity)
    linear_combination -hd
  have := zuc_parity r
  have := zuc_parity t
  omega

variable {d e x y P N W A B u z : ℤ}

theorem side_size (hp : 9≤P) (ha : A=P-1 ∨ A=P+1) :
    0<A ∧ 4*A^2≤5*P^2 ∧ (P-A)^2=1 := by
  rcases ha with rfl|rfl <;> refine ⟨by omega,by nlinarith,by ring⟩

theorem diagonal (hp : 9≤P) (ha : A=P-1 ∨ A=P+1) (hd : P≤|d|)
    (hx : 81≤x^2) (hxy : 2*x^2≤y^2)
    (hl : 2*y^2-2*x^2+1=N)
    (hu : 2*(P*y+d)^2-2*(P*x+e)^2+1=P^2*N)
    (hz : 2*d^2-2*e^2+A^2=0) : False := by
  obtain ⟨_,hA,hsg⟩ := side_size hp ha
  have h1 : 2*(d*y-e*x)=A := by
    apply mul_left_cancel₀ (show 2*P ≠ 0 by positivity)
    linear_combination hu - P^2*hl - hz + hsg
  have h2 : 4*A^2≤5*d^2 := by
    have := sq_le_sq.mpr (show |P|≤|d| by rw [abs_of_pos (by omega : 0<P)];exact hd)
    linarith
  have hv : 8*e^2≤13*d^2 := by linarith only [h2,hz]
  have h3 : (2*d*y-A)^2=4*e^2*x^2 := by
    rw [show 2*d*y-A=2*e*x by linarith only [h1]];ring
  have hd0 : d≠0 := by intro hh;rw [hh,abs_zero] at hd;omega
  linarith only [h3,sq_nonneg (2*d*y-10*A),h2,
    mul_le_mul_of_nonneg_right hv (sq_nonneg x),
    mul_le_mul_of_nonneg_right hxy (sq_nonneg d),
    mul_le_mul_of_nonneg_right hx (sq_nonneg d),sq_pos_of_ne_zero hd0]

theorem scale_error (hp : 9≤P) (hn : 0<N) (hw : 0<W) (hW : W^2≤3*N*P)
    (hx : 0≤x) (hu : 0≤u) (hs : N≤3*x^2) (ht : P^2*N≤3*u^2)
    (he : |u^2-P^2*x^2|<P^2*W) :
    4*(u-P*x)^2≤9*P^3 := by
  have h1 : 4*P^2*N≤3*(u+P*x)^2 := by
    have h2 := mul_le_mul_of_nonneg_left hs (sq_nonneg P)
    rcases le_total u (P*x) with h|h
    · have := mul_le_mul_of_nonneg_left h hu
      linarith only [ht,h2,this]
    · have := mul_le_mul_of_nonneg_left h (show 0≤P*x by positivity)
      linarith only [ht,h2,this]
  have h2 : (u^2-P^2*x^2)^2≤(P^2*W)^2 := by
    exact sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0<P^2*W)];exact he.le)
  apply le_of_mul_le_mul_right _ (show 0<P^2*N by positivity)
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg (u-P*x)),
    mul_le_mul_of_nonneg_left hW (show 0≤P^4 by positivity)]

theorem strict_size (hp : 9≤P) (ha : 4*A^2≤5*P^2) (hb : 4*B^2≤5*P^2)
    (hd : 4*d^2≤9*P^3) (he : 4*e^2≤9*P^3) :
    |2*B^2*d^2-2*A^2*e^2+A^2*B^2|<8*P^5 := by
  have h1 := mul_le_mul hb hd (by positivity) (by positivity)
  have h2 := mul_le_mul ha he (by positivity) (by positivity)
  have h3 := mul_le_mul ha hb (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hp (show 0≤P^4 by positivity)
  rw [abs_lt]
  constructor <;> linarith only [h1,h2,h3,h4,
    show 0<P^5 by positivity,show 0≤A^2*B^2 by positivity,
    show 0≤B^2*d^2 by positivity,show 0≤A^2*e^2 by positivity]

end ShortSplice

namespace ShortSplice

theorem split_square {a b k : ℕ} (hh : 3^k∣a*b) : 3^k∣a^2 ∨ 3^k∣b^2 := by
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hh
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (show u∣3^k from ⟨v,he.symm⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    (show v∣3^k from ⟨u,by rw [mul_comm,he]⟩)
  rw [←he,sq,sq]
  rcases le_total i j with h|h
  · have hh : u∣v := by rw [hi,hj];exact pow_dvd_pow _ h
    exact .inr (mul_dvd_mul (hh.trans hv) hv)
  · have hh : v∣u := by rw [hi,hj];exact pow_dvd_pow _ h
    exact .inl (mul_dvd_mul hu (hh.trans hu))

theorem lift_square {u x k : ℕ} (hle : x≤u) (he : u^2%3^k=x^2%3^k) (P : ℤ) :
    ∃ B : ℤ, (B=P-1 ∨ B=P+1) ∧
      (3:ℤ)^k∣((u:ℤ)-P*x)^2-B^2*x^2 := by
  have hh : x^2 ≡ u^2 [MOD 3^k] := he.symm
  have hh' := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle 2)).mp hh
  rw [show u^2-x^2=(u-x)*(u+x) by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring] at hh'
  have hj : (3:ℤ)^k∣(u:ℤ)^2-x^2 := by exact_mod_cast hh.dvd
  rcases split_square hh' with ht|ht
  · have hv := Int.ofNat_dvd.mpr ht
    push_cast [Nat.cast_sub hle] at hv
    refine ⟨P-1,.inl rfl,?_⟩
    rw [show ((u:ℤ)-P*x)^2-(P-1)^2*x^2 =
      (1-P)*((u:ℤ)^2-x^2)+P*((u:ℤ)-x)^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hv _)
  · have hv := Int.ofNat_dvd.mpr ht
    push_cast at hv
    refine ⟨P+1,.inr rfl,?_⟩
    rw [show ((u:ℤ)-P*x)^2-(P+1)^2*x^2 =
      (1+P)*((u:ℤ)^2-x^2)-P*((u:ℤ)+x)^2 by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hv _)

theorem remainder {y z x s k J : ℕ} (hs : 0<s) (hk : 3*s+2≤k) (hj : k≤J)
    (hx : 2*y^2+1=2*x^2+3^J) (hd : TernaryGap.Clean J (x^2))
    (hz : DenseGap.Dense (J+2*s) z) (hy : y≤z)
    (he : z^2%3^k=y^2%3^k) :
    (3:ℤ)^s≤|(z:ℤ)-3^s*y| := by
  let P := (3:ℤ)^s
  let d := P*y-z
  have hsm : 9*P^3∣(3:ℤ)^k := by
    have := pow_dvd_pow (3:ℤ) hk
    rw [pow_add,mul_comm 3 s,pow_mul,mul_comm] at this
    exact this
  by_contra! hn
  have ha : |d|<(3:ℤ)^s := by
    unfold d P
    rw [abs_sub_comm];exact hn
  rcases DenseGap.signs hz (by omega) hy he with h|h
  · have h1 := Int.ofNat_dvd.mpr h
    push_cast [Nat.cast_sub hy] at h1
    apply TernaryGap.no_lift hs (by omega : 3*s+2≤J) hx (fun i hi => hd i (by omega))
      (.inl rfl) ha
    rw [show ((3:ℤ)^s-1)*y-d=(z:ℤ)-y by unfold d P;ring]
    exact hsm.trans h1
  · have h1 := Int.ofNat_dvd.mpr h
    push_cast at h1
    apply TernaryGap.no_lift hs (by omega : 3*s+2≤J) hx (fun i hi => hd i (by omega))
      (.inr rfl) ha
    rw [show ((3:ℤ)^s+1)*y-d=(z:ℤ)+y by unfold d P;ring]
    exact hsm.trans h1

end ShortSplice

namespace ShortSplice
variable {d e x y P N W A B v : ℤ}

theorem cancel_two (hw : Odd W) (hh : W∣2*v) : W∣v := by
  obtain ⟨j,hj⟩ := hw
  have he : W*v-j*(2*v)=v := by rw [hj];ring
  exact he ▸ (show W∣W*v-j*(2*v) from dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hh j))

theorem force (hp : 9≤P) (hpo : Odd P) (hw : Odd W) (hW : P^5≤W)
    (ha : A=P-1 ∨ A=P+1) (hb : B=P-1 ∨ B=P+1)
    (hd : 4*d^2≤9*P^3) (he : 4*e^2≤9*P^3)
    (h1 : W∣d^2-A^2*y^2) (h2 : W∣e^2-B^2*x^2)
    (h3 : W∣2*y^2-2*x^2+1) :
    2*d^2-2*e^2+A^2=0 := by
  have to_half (C : ℤ) (h : C=P-1 ∨ C=P+1) : ∃ a : ℤ, C=2*a := by
    obtain ⟨i,hi⟩ := hpo
    rcases h with h|h
    · exact ⟨i,by omega⟩
    · exact ⟨i+1,by omega⟩
  obtain ⟨a,hA⟩ := to_half A ha
  obtain ⟨b,hB⟩ := to_half B hb
  obtain ⟨hAp,hAs,_⟩ := side_size hp ha
  obtain ⟨hBp,hBs,_⟩ := side_size hp hb
  let E := 2*B^2*d^2-2*A^2*e^2+A^2*B^2
  let F := b^2*d^2-a^2*e^2+2*a^2*b^2
  have hEF : E=2*(2*(2*F)) := by unfold E F;rw [hA,hB];ring
  have hE : W∣E := by
    rw [show E=2*B^2*(d^2-A^2*y^2)-2*A^2*(e^2-B^2*x^2)+
       A^2*B^2*(2*y^2-2*x^2+1) by unfold E;ring]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_right h3 _)
  have hs : |E|<8*P^5 := strict_size hp hAs hBs hd he
  rw [hEF] at hE
  have hF := cancel_two hw (cancel_two hw (cancel_two hw hE))
  have h0 : F=0 := by
    by_contra hn
    have hdv : W∣|F| := by
      rw [abs_eq_max_neg]
      rcases le_total F (-F) with h|h
      · rw [max_eq_right h];exact dvd_neg.mpr hF
      · rw [max_eq_left h];exact hF
    have hu := Int.le_of_dvd (abs_pos.mpr hn) hdv
    rw [hEF,abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at hs
    linarith only [hu,hs,hW]
  have hz : 2*B^2*d^2-2*A^2*e^2+A^2*B^2=0 := by
    change E=0
    rw [hEF,h0];ring
  by_cases hh : A=B
  · rw [←hh] at hz
    apply mul_left_cancel₀ (show A^2≠0 by positivity)
    linear_combination hz
  · have hab : (a-b)^2=1 := by
      rcases (show a-b=1 ∨ a-b= -1 by omega) with h|h <;> rw [h] <;> norm_num
    rw [hA,hB] at hz
    exact (zuc_mixed_zero (by omega : a≠0) (by omega : b≠0) hab hz).elim

end ShortSplice

namespace ShortSplice
open DenseGap

structure Pair (J x y : ℕ) : Prop where
  shift : Shift J y
  eqn : 2*y^2+1=2*x^2+3^J
  top : 3^J≤3*x^2
  clean : TernaryGap.Clean J (x^2)

variable {x y J z u k s : ℕ}

theorem near_scale (g : Pair J x y) (h : Pair (J+2*s) u z) (hs : 2≤s) :
    x≤u ∧ y≤z ∧ 81≤x^2 ∧ 2*x^2≤y^2 := by
  have hs' := g.shift.length
  have hn := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hs'
  have hp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show J+1≤J+2*s by omega)
  rw [pow_succ] at hp
  have hx := g.top
  have hu := h.top
  have hz := h.shift.top
  have hy := g.shift.bound
  have he := g.eqn
  exact ⟨by nlinarith,by nlinarith,by omega,by omega⟩

theorem err {J a b : ℕ} (hs : 2≤s) (hw : 2*k≤J+s+1)
    (hb : 3^J≤3*a^2) (hc : 3^(J+2*s)≤3*b^2)
    (hi : b^2/3^(k+2*s)=a^2/3^k) :
    4*((b:ℤ)-3^s*a)^2≤9*((3:ℤ)^s)^3 := by
  let P := (3:ℕ)^s
  let W := (3:ℕ)^k
  let N := (3:ℕ)^J
  have hp : 9≤P := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hs
  have hr : W^2≤3*N*P := by
    have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hw
    rw [mul_comm 2 k,pow_mul,pow_succ' 3 (J+s),pow_add 3 J,←mul_assoc] at hh
    exact hh
  rw [pow_add,mul_comm 2 s,pow_mul,mul_comm] at hc
  have h₁ : P^2*N≤3*b^2 := hc
  have h₂ : b^2/(W*P^2)=(P^2*a^2)/(W*P^2) := by
    rw [mul_comm (P^2) (a^2),Nat.mul_div_mul_right _ _ (by unfold P;positivity)]
    rw [pow_add,mul_comm 2 s,pow_mul] at hi
    exact hi
  have hP : 0<W*P^2 := by unfold W P;positivity
  have ht := Nat.mod_add_div (b^2) (W*P^2)
  have hu := Nat.mod_add_div (P^2*a^2) (W*P^2)
  have ht' := Nat.mod_lt (b^2) hP
  have hu' := Nat.mod_lt (P^2*a^2) hP
  rw [h₂] at ht
  have hq : |(b:ℤ)^2-(P:ℤ)^2*a^2|<(P:ℤ)^2*W := by
    rw [abs_lt,mul_comm ((P:ℤ)^2) (W:ℤ)]
    constructor
    · rw [neg_lt_sub_iff_lt_add]
      exact_mod_cast (show P^2*a^2<W*P^2+b^2 by omega)
    · rw [sub_lt_iff_lt_add]
      exact_mod_cast (show b^2<W*P^2+P^2*a^2 by omega)
  have hh := scale_error (P:=(P:ℤ)) (W:=(W:ℤ)) (N:=(N:ℤ)) (x:=(a:ℤ)) (u:=(b:ℤ))
    (by omega) (by unfold N;positivity) (by unfold W;positivity)
    (by exact_mod_cast hr) (by positivity) (by positivity) (by exact_mod_cast hb)
    (by exact_mod_cast h₁) hq
  unfold P at hh
  push_cast at hh
  exact hh

theorem far (g : Pair J x y) (h : Pair (J+2*s) u z) (hs : 2≤s) (hk : k≤J)
    (hX : u^2/3^(k+2*s)=x^2/3^k) (lX : u^2%3^k=x^2%3^k)
    (hY : z^2/3^(k+2*s)=y^2/3^k) (lY : z^2%3^k=y^2%3^k) :
    k<5*s ∧ J+3≤11*s := by
  have hcut := splice h.shift g.shift rfl (by omega : 0<s) hk hY lY
  suffices k<5*s from ⟨this,by omega⟩
  by_contra! hn
  obtain ⟨hxu,hyz,hx,hxy⟩ := near_scale g h hs
  have h₁ : 3^J≤3*y^2 := by have := g.top;omega
  have h₂ : 3^(J+2*s)≤3*z^2 := by have := h.eqn;have := h.shift.top;omega
  have he := err hs hcut.2 g.top h.top hX
  have hd := err hs hcut.2 h₁ h₂ hY
  have hm := remainder (by omega : 0<s) (by omega : 3*s+2≤k) hk g.eqn g.clean
    h.shift.digits hyz lY
  obtain ⟨A,hA,hA'⟩ := lift_square hyz lY ((3:ℤ)^s)
  obtain ⟨B,hB,hB'⟩ := lift_square hxu lX ((3:ℤ)^s)
  have hp : 9≤(3:ℤ)^s := by exact_mod_cast
    (show 9≤(3:ℕ)^s from Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hs)
  have ho : Odd (3:ℤ) := ⟨1,by decide⟩
  have hW : ((3:ℤ)^s)^5≤(3:ℤ)^k := by
    rw [←pow_mul,mul_comm s 5]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn
  have hL : 2*(y:ℤ)^2-2*(x:ℤ)^2+1=3^J := by
    have hi : 2*(y:ℤ)^2+1=2*(x:ℤ)^2+3^J := by exact_mod_cast g.eqn
    linarith
  have hv := force hp ho.pow ho.pow hW hA hB hd he hA' hB'
    (by rw [hL];exact pow_dvd_pow 3 hk)
  apply diagonal hp hA hm (by exact_mod_cast hx) (by exact_mod_cast hxy) hL _ hv
  have hR : 2*(z:ℤ)^2+1=2*(u:ℤ)^2+3^(J+2*s) := by exact_mod_cast h.eqn
  rw [pow_add,mul_comm 2 s,pow_mul] at hR
  linarith only [hR]

end ShortSplice

namespace ShortSplice
open DenseGap

/-- The words tested by the long primitive question, with no period restriction
and a weaker minimum length. -/
def Both (w : List ℕ) : Prop := Good w ∧ IsSquare (Nat.ofDigits 3 w)

theorem pair_of_word {w : List ℕ} (h : Both w) :
    ∃ x y, Nat.ofDigits 3 w=x^2 ∧ raised w=y^2 ∧ Pair w.length x y := by
  have hd := h.1.2.2.1
  obtain ⟨y,hy,sh⟩ := good_shift h.1
  obtain ⟨x,hx⟩ := h.2
  rw [←sq] at hx
  have he := inputs hd
  unfold raised at hy
  rw [hx,hy] at he
  have hv := sh.top
  have hu : 3^w.length≤3*x^2 := by omega
  exact ⟨x,y,hx,hy,sh,he.1,hu,fun i _ => he.2.2 i⟩

theorem split_low {p q : List ℕ} (hp : ∀ d∈p,d≤1) :
    Nat.ofDigits 3 (p++q)/3^p.length=Nat.ofDigits 3 q ∧
    Nat.ofDigits 3 (p++q)%3^p.length=Nat.ofDigits 3 p := by
  have hh := (inputs hp).2.1
  have ht : Nat.ofDigits 3 p<3^p.length := by omega
  rw [Nat.ofDigits_append,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,zero_add]
  exact ⟨rfl,rfl⟩

theorem linear_deletion {p b q : List ℕ} {s : ℕ} (hs : 0<s) (hb : b.length=2*s)
    (h : Both (p++b++q)) (g : Both (p++q)) :
    2≤s ∧ q.length<p.length+s ∧ p.length≤q.length+s+1 ∧ p.length<5*s ∧
    (p++q).length+3≤11*s ∧ 2*((p++b++q).length+3)≤13*b.length := by
  obtain ⟨hs',hhi,hlo⟩ := deletion hs hb h.1 g.1
  obtain ⟨u,z,hu,hz,h1⟩ := pair_of_word h
  obtain ⟨x,y,hx,hy,g1⟩ := pair_of_word g
  have h2 : ∀ d∈p++b,d≤1 := fun d hd => h.1.2.2.1 d (List.mem_append_left q hd)
  have h3 : ∀ d∈p,d≤1 := fun d hd => g.1.2.2.1 d (List.mem_append_left q hd)
  have a1 := split_word (q:=q) h2
  have b1 := split_word (q:=q) h3
  have c1 := split_word (q:=b++q) h3
  have a2 := split_low (q:=q) h2
  have b2 := split_low (q:=q) h3
  have c2 := split_low (q:=b++q) h3
  rw [hz,List.length_append,hb] at a1
  rw [hy] at b1
  rw [←List.append_assoc,hz] at c1
  rw [hu,List.length_append,hb] at a2
  rw [hx] at b2
  rw [←List.append_assoc,hu] at c2
  rw [List.length_append,List.length_append,hb,add_right_comm] at h1
  rw [List.length_append] at g1
  have ht := far g1 h1 hs' (show p.length≤p.length+q.length by omega)
    (a2.1.trans b2.1.symm) (c2.2.trans b2.2.symm)
    (a1.1.trans b1.1.symm) (c1.2.trans b1.2.symm)
  simp only [List.length_append]
  exact ⟨hs',hhi,hlo,ht.1,ht.2,by omega⟩

end ShortSplice

#print axioms ShortSplice.zuc_cancel
#print axioms ShortSplice.zuc_parity
#print axioms ShortSplice.zuc_mixed_zero
#print axioms ShortSplice.side_size
#print axioms ShortSplice.diagonal
#print axioms ShortSplice.scale_error
#print axioms ShortSplice.strict_size
#print axioms ShortSplice.split_square
#print axioms ShortSplice.lift_square
#print axioms ShortSplice.remainder
#print axioms ShortSplice.cancel_two
#print axioms ShortSplice.force
#print axioms ShortSplice.Pair
#print axioms ShortSplice.near_scale
#print axioms ShortSplice.err
#print axioms ShortSplice.far
#print axioms ShortSplice.Both
#print axioms ShortSplice.pair_of_word
#print axioms ShortSplice.split_low
#print axioms ShortSplice.linear_deletion
