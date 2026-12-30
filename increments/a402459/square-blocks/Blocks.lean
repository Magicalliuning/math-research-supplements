import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Digits.Lemmas

/-!
Square blocks and the separation of shifted ternary squares.
Liuning Peng (@Magicalliuning), with OpenAI Codex.
-/

namespace DenseGap

def Dense (L y : ℕ) : Prop := ∀ i<L, 1≤y^2/3^i%3

theorem lower {L y : ℕ} (h : Dense L y) (k : ℕ) (hk : k≤L) :
    3^k≤2*(y^2%3^k)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := Nat.mod_add_div (y^2%(3^k*3)) (3^k)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at ht
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (3^k) (h k hk)
    rw [pow_succ]
    omega

theorem step {L R a y q : ℕ} (hd : Dense L y) (hr : R<L) (ha : ¬3∣a)
    (h : y^2+q=a^2*3^R) (hq : 0<q) : 3^R<q := by
  by_contra! hs
  have h1 : a^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : a%3=1 ∨ a%3=2) with hh|hh <;> rw [hh]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 1≤a^2 by omega)
  have ht3 : t%3=0 := by omega
  rw [ht,add_mul,one_mul] at h
  have hlt : y^2<(t+1)*3^R := by rw [add_mul,one_mul];omega
  have hdiv : y^2/3^R=t := by
    have h0 : 0<3^R := by positivity
    have h2 := (Nat.div_lt_iff_lt_mul h0).mpr hlt
    have h3 := (Nat.le_div_iff_mul_le h0).mpr (by omega : t*3^R≤y^2)
    omega
  have := hd R hr
  omega

theorem positive_gap {L k z y a : ℕ} (hd : Dense L z) (hl : 2*k≤L)
    (he : z=a*3^k+y) :
    (3^k)^2+2*y^2≤4*y*z+1 := by
  let q := 2*a*3^k*y+y^2
  have hh := lower hd (2*k) hl
  have h0 : z^2%3^(2*k)=q%3^(2*k) := by
    rw [show z^2=q+a^2*3^(2*k) by unfold q;rw [he,mul_comm 2 k,pow_mul];ring]
    exact Nat.add_mul_mod_self_right _ _ _
  rw [h0,mul_comm 2 k,pow_mul] at hh
  have hv := Nat.mod_le q ((3^k)^2)
  unfold q at *
  linarith only [hh,hv,congrArg (fun t => t*y) he]

theorem negative_gap {L k z y a : ℕ} (hd : Dense L z) (hl : 2*k<L)
    (hy : 0<y) (ha : ¬3∣a) (he : z+y=a*3^k) :
    (3^k)^2<2*y*z+y^2 := by
  rw [←pow_mul,mul_comm k 2]
  apply step hd hl ha _ (by positivity)
  rw [mul_comm 2 k,pow_mul,←mul_pow,←he]
  ring

theorem length_pos {L J k z y a : ℕ} (hd : Dense L z) (hl : 2*k≤L)
    (hy : 0<y) (hs : y^2<3^J) (ht : z^2<3^L) (he : z=a*3^k+y) :
    4*k≤L+J+2 := by
  have hg := positive_gap hd hl he
  have h1 : ((3:ℕ)^k)^2<4*y*z := by nlinarith
  have hh := Nat.pow_lt_pow_left h1 (by decide : 2≠0)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_assoc] at hh
  have hu := Nat.mul_le_mul hs.le ht.le
  rw [←pow_add] at hu
  by_contra! hn
  have hb := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show J+L+3≤k*(2*2) by omega)
  rw [pow_add 3 (J+L)] at hb
  linarith only [hh,hu,hb, Nat.zero_le (3^(J+L))]

end DenseGap

namespace DenseGap
variable {k J L n z y : ℕ}

theorem signs (hd : Dense L z) (hL : 0<L) (hzy : y≤z)
    (he : z^2%3^k=y^2%3^k) : 3^k∣z-y ∨ 3^k∣z+y := by
  have ht := hd 0 hL
  rw [pow_zero,Nat.div_one,Nat.pow_mod] at ht
  have hu : ¬3∣z := by
    intro h
    rw [Nat.mod_eq_zero_of_dvd h] at ht
    contradiction
  have hh : y^2 ≡ z^2 [MOD 3^k] := he.symm
  have hh' := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hzy 2)).mp hh
  rw [show z^2-y^2=(z-y)*(z+y) by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hzy
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring] at hh'
  by_cases ha : 3∣z+y
  · have ht' : ¬3∣z-y := by omega
    exact .inr (((Nat.prime_three.coprime_iff_not_dvd.mpr ht').pow_left _).dvd_of_dvd_mul_left hh')
  · exact .inl (((Nat.prime_three.coprime_iff_not_dvd.mpr ha).pow_left _).dvd_of_dvd_mul_right hh')

theorem small (hs : y^2<3^J) (ht : z^2<3^L) (hyz : y<z) (hi : L+J+1<4*k) :
    2*y*z+y^2< (3^k)^2 := by
  have h1 : 2*y*z+y^2≤3*y*z := by nlinarith
  have h2 := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hs.le ht
    (show 0<(3:ℕ)^J by positivity)) (by decide : 0<(3:ℕ)^2)
  have h3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2+(J+L)≤k*(2*2) by omega)
  rw [pow_add,pow_add 3 J,pow_mul 3 k,pow_mul] at h3
  by_contra! hn
  have h4 := Nat.pow_le_pow_left (hn.trans h1) 2
  rw [mul_pow,mul_pow,mul_assoc] at h4
  exact (not_lt.mpr (h3.trans h4)) h2

theorem reflect {k : ℕ} (hd : Dense L z) (hs : y^2<3^J) (ht : z^2<3^L) (hj : J<L)
    (hy : 0<y) (hyz : y<z) (hi : L+J+1<4*k) (he : 3^k∣z+y) :
    ∃ n, k≤n ∧ L=2*n ∧ z+y=3^n := by
  by_cases hl : 2*k<L
  · obtain ⟨a,ha⟩ := he
    rw [mul_comm] at ha
    have hv : 3∣a := by
      by_contra hn
      exact (not_lt.mpr (small hs ht hyz hi).le) (negative_gap hd hl hy hn ha)
    obtain ⟨b,hb⟩ := hv
    have hh : 3^(k+1)∣z+y := by
      refine ⟨b,?_⟩
      rw [ha,hb,pow_succ];ring
    obtain ⟨n,h1,h2,h3⟩ := reflect (k:=k+1) hd hs ht hj hy hyz (by omega) hh
    exact ⟨n,by omega,h2,h3⟩
  have hv := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show L≤2*k by omega)
  rw [mul_comm 2 k,pow_mul] at hv
  have hz : z<3^k := by
    by_contra! hn
    exact (not_lt.mpr (hv.trans (Nat.pow_le_pow_left hn 2))) ht
  have heq : z+y=3^k := by
    obtain ⟨b,hb⟩ := he
    rcases (show b=0 ∨ b=1 ∨ 2≤b by omega) with hh|hh|hh
    · rw [hh,mul_zero] at hb;omega
    · simpa [hh] using hb
    · have := Nat.mul_le_mul_left (3^k) hh;omega
  refine ⟨k,le_rfl,?_,heq⟩
  by_contra hn
  have h1 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show J+1≤L by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show L+1≤2*k by omega)
  rw [pow_succ] at h1
  rw [pow_succ,mul_comm 2 k,pow_mul,← heq] at h2
  nlinarith [sq_nonneg ((z:ℤ)-y)]
termination_by L-2*k
decreasing_by omega

theorem separation (hd : Dense L z) (hs : y^2<3^J) (ht : z^2<3^L) (hj : J<L)
    (hy : 0<y) (hyz : y<z) (he : z^2%3^k=y^2%3^k) :
    4*k≤L+J+2 ∨ ∃ n, k≤n ∧ L=2*n ∧ z+y=3^n := by
  rcases signs hd (by omega) hyz.le he with hh|hh
  · left
    have ht' : 2*k≤L := by
      by_contra! hn
      have h1 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn.le
      rw [mul_comm 2 k,pow_mul] at h1
      have h2 := Nat.le_of_dvd (by omega : 0<z-y) hh
      have h3 := Nat.pow_le_pow_left (show 3^k≤z by omega) 2
      omega
    obtain ⟨a,ha⟩ := hh
    rw [mul_comm] at ha
    exact length_pos hd ht' hy hs ht (by omega : z=a*3^k+y)
  · by_cases hi : 4*k≤L+J+1
    · exact .inl (by omega)
    · exact .inr (reflect hd hs ht hj hy hyz (by omega) hh)

theorem suffix (hd : Dense L z) (ht : z^2<3^L) (hk : 0<k) (hl : k<L)
    (he : z^2%3^k=y^2) :
    3*k≤L+2 ∨ L=2*k ∧ z+y=3^k := by
  have hs := Nat.mod_lt (z^2) (by positivity : 0<(3:ℕ)^k)
  rw [he] at hs
  have hz := lower hd k hl.le
  rw [he] at hz
  have hp : 1<(3:ℕ)^k := Nat.one_lt_pow (by omega) (by decide)
  have hy : 0<y := by nlinarith
  have h1 := lower hd (k+1) hl
  have h2 := Nat.mod_le (z^2) (3^(k+1))
  rw [pow_succ 3 k] at h1 h2
  have hyz : y<z := by nlinarith
  have he' : z^2%3^k=y^2%3^k := by rw [he,Nat.mod_eq_of_lt hs]
  rcases separation hd hs ht hl hy hyz he' with hc|⟨n,hn,hL,hh⟩
  · exact .inl (by omega)
  have hnk : n=k := by
    by_contra! hn'
    have h3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show k+1≤n by omega)
    rw [pow_succ] at h3
    have e1 : z^2=y^2+3^n*(z-y) := by
      rw [←hh];nlinarith [congrArg (fun v => (z+y)*v) (Nat.sub_add_cancel hyz.le)]
    have e2 := lower hd n (by omega)
    rw [e1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : y^2<3^n)] at e2
    omega
  exact .inr (by subst n;exact ⟨hL,hh⟩)

end DenseGap

namespace DenseGap
variable {s L z a P : ℕ}

theorem close_pair {b : ℕ} (hp : 1<P) (ha : P≤2*a^2+1) (hb : P≤2*b^2+1)
    (h : 2*a*b<P) : a=b ∧ 2*a^2+1=P := by
  rcases lt_trichotomy a b with hh|hh|hh
  · by_cases he : a=0
    · subst a
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] at ha
      omega
    nlinarith
  · subst b;exact ⟨rfl,by nlinarith⟩
  · by_cases he : b=0
    · subst b
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] at hb
      omega
    nlinarith

theorem positive_front {b : ℕ} (hP : 1<P) (ha : P^3≤2*z^2+1)
    (hb : P≤2*(z^2%P)+1) (hz : z=a*P+b) (hh : z^2/P^2=a^2) :
    a=b ∧ 2*a^2+1=P := by
  have hP2 : 0<P^2 := by positivity
  have ht := (Nat.div_lt_iff_lt_mul hP2).mp (show z^2/P^2<a^2+1 by omega)
  have h1 : P≤2*a^2+1 := by
    by_contra! hn
    have h2 := Nat.mul_le_mul_right (P^2) (show 2*(a^2+1)≤P by omega)
    linarith only [show z^2+1≤(a^2+1)*P^2 by omega,h2,ha]
  have h2 : P≤2*b^2+1 := by
    rw [show z^2=b^2+P*(a^2*P+2*a*b) by rw [hz];ring,Nat.add_mul_mod_self_left] at hb
    exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) _)
  apply close_pair hP h1 h2
  by_contra! hn
  rw [hz] at ht
  linarith only [ht,Nat.mul_le_mul_right P hn,Nat.zero_le (b^2)]

theorem negative_front {b : ℕ} (hP : 1<P) (ho : P%2=1)
    (ha : P^3≤2*z^2+1) (hb : P≤2*(z^2%P)+1)
    (hw : P^2≤2*(z^2%P^2)+1) (hz : z+b=a*P) (hh : z^2/P^2+1=a^2) : False := by
  have hP2 : 0<P^2 := by positivity
  have ht := (Nat.div_lt_iff_lt_mul hP2).mp (show z^2/P^2<a^2 by omega)
  have h1 : P<2*a^2 := by
    by_contra! hn
    have h2 := Nat.mul_le_mul_right (P^2) hn
    linarith only [show z^2+1≤a^2*P^2 by omega,h2,ha]
  have h2 : P≤2*b^2+1 := by
    have h4 : z^2%P=b^2%P := by
      have h5 : z^2+P*(2*a*b)=b^2+P*(a^2*P) := by
        linarith only [congrArg (fun t => t^2) hz,congrArg (fun t => 2*b*t) hz]
      simpa only [Nat.add_mul_mod_self_left] using congrArg (fun t => t%P) h5
    rw [h4] at hb
    exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) _)
  have h3 : 2*a*b<P := by
    have h4 := Nat.mod_add_div (z^2) (P^2)
    have h5 := congrArg (fun t => P^2*t) hh
    have h6 : 2*a*b*P≤P^2+1 := by
      linarith only [h4,h5,hw,congrArg (fun t => t^2) hz,
        congrArg (fun t => 2*b*t) hz,Nat.zero_le (z*b)]
    by_contra! hn
    have h7 : P+1≤2*a*b := by rw [mul_assoc] at hn ⊢;omega
    nlinarith only [h6,hP,Nat.mul_le_mul_right P h7]
  have := (close_pair hP (by omega) h2 h3).2
  omega

theorem front (hd : Dense L z) (hs : 0<s) (hl : 3*s≤L)
    (he : z^2/3^(2*s)=a^2 ∨ z^2/3^(2*s)+1=a^2) :
    L=3*s ∧ 2*a^2+1=3^s ∧ z=a*(3^s+1) := by
  let P := (3:ℕ)^s
  have hP : 1<P := Nat.one_lt_pow (by omega) (by decide)
  have hP2 : 0<P^2 := by positivity
  have hp := lower hd L le_rfl
  have hq := Nat.mod_le (z^2) (3^L)
  have ha : P^3≤2*z^2+1 := by
    have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl
    rw [mul_comm 3 s,pow_mul] at this
    unfold P;omega
  have hb := lower hd s (by omega)
  have hw := lower hd (2*s) (by omega)
  rw [mul_comm 2 s,pow_mul] at hw he
  change z^2/P^2=a^2 ∨ z^2/P^2+1=a^2 at he
  rcases he with he|he
  · have hh := (Nat.le_div_iff_mul_le hP2).mp (show a^2≤z^2/P^2 from he.ge)
    have hi : a*P≤z := by
      by_contra! hn
      rw [←mul_pow] at hh
      exact (not_lt.mpr hh) (Nat.pow_lt_pow_left hn (by decide))
    obtain ⟨b,hh'⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨rfl,heq⟩ := positive_front hP ha hb hh' he
    refine ⟨?_,heq,by change z=a*(P+1);rw [hh'];ring⟩
    by_contra hn
    have hu := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 3*s+1≤L by omega)
    rw [pow_succ 3 (3*s),mul_comm 3 s,pow_mul] at hu
    have ht := (Nat.div_lt_iff_lt_mul hP2).mp (show z^2/P^2<a^2+1 by omega)
    change P^3*3≤3^L at hu
    change 2*a^2+1=P at heq
    linarith only [hu,show z^2+1≤(a^2+1)*P^2 by omega,hp,hq,hP2,congrArg (fun t => t*P^2) heq,
      Nat.mul_le_mul_right (P^2) (show 2≤P from hP)]
  · have hh := (Nat.div_lt_iff_lt_mul hP2).mp (show z^2/P^2<a^2 by omega)
    have hi : z≤a*P := by
      by_contra! hn
      rw [←mul_pow] at hh
      exact (not_lt.mpr (Nat.pow_le_pow_left hn.le 2)) hh
    obtain ⟨b,hh'⟩ := Nat.exists_eq_add_of_le hi
    have ho : P%2=1 := by unfold P;rw [Nat.pow_mod];simp
    exact (negative_front hP ho ha hb hw hh'.symm he).elim

theorem canonical_front (hd : Dense L z) (hs : 0<s) (hl : 3*s≤L)
    (ht : 2*3^L≤3*z^2) :
    z^2/3^(2*s)≠a^2 ∧ z^2/3^(2*s)+1≠a^2 := by
  suffices ¬(z^2/3^(2*s)=a^2 ∨ z^2/3^(2*s)+1=a^2) from not_or.mp this
  intro he
  obtain ⟨hL,ha,hz⟩ := front hd hs hl he
  have hp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤s from hs)
  rw [pow_one] at hp
  have hb := Nat.pow_le_pow_left hp 2
  rw [hL,mul_comm 3 s,pow_mul,hz,mul_pow] at ht
  have h1 := congrArg (fun t => t*(3^s+1)^2) ha
  have h2 := Nat.mul_le_mul_right ((3^s)^2) hp
  have h3 := Nat.mul_le_mul_right (3^s) hp
  linarith only [ht,h1,h2,h3,hp,hb]

end DenseGap

namespace DenseGap
variable {P T a z b c s L : ℕ}

theorem interval (hT : 9∣T) (hp : 81*P≤T) (ht : 5*T≤6*z^2+3)
    (hb : P≤3*b^2) (h₁ : z^2≤a^2+c) (h₂ : a^2≤z^2+c)
    (he : z=a+b ∨ a=z+b) :
    P*T≤c^2 := by
  by_contra! hn
  have h9 : 9*c+6≤T := by
    by_contra! h
    have hu : 9*c<T := by
      by_contra! hc
      linarith only [Nat.pow_le_pow_left hc 2,hn,Nat.mul_le_mul_right T hp]
    omega
  have h3 : 3*T≤(z+a)^2 := by
    rcases he with he|he
    · subst z
      nlinarith only [h₁,ht,h9,Nat.zero_le (a*b)]
    · subst a
      nlinarith only [h₂,ht,h9,Nat.zero_le (z*b)]
  have h4 : b*(z+a)≤c := by
    rcases he with he|he
    · subst z;linarith only [h₁]
    · subst a;linarith only [h₂]
  have h5 := Nat.pow_le_pow_left h4 2
  rw [mul_pow] at h5
  linarith only [h5,Nat.mul_le_mul_right T hb,Nat.mul_le_mul_left (b^2) h3,hn]

theorem distance (hd : Dense L z) (ht : 5*3^L≤6*z^2+3)
    (hs : 0<s) (hl : s+4≤L)
    (h₁ : z^2≤(a*3^s)^2+c) (h₂ : (a*3^s)^2≤z^2+c) :
    3^(L+s)≤c^2 := by
  let P := (3:ℕ)^s
  have hp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl
  rw [add_comm s 4,pow_add] at hp
  have hP : 3≤P := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1≤s from hs)
  obtain ⟨b,he⟩ : ∃ b, z=a*P+b ∨ a*P=z+b := by
    rcases le_total (a*P) z with h|h
    · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h;exact ⟨b,Or.inl hb⟩
    · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h;exact ⟨b,Or.inr hb⟩
  have hmod : z^2%P=b^2%P := by
    rcases he with he|he
    · rw [show z^2=b^2+P*(a^2*P+2*a*b) by rw [he];ring,Nat.add_mul_mod_self_left]
    · have he' : z^2+P*(2*a*b)=b^2+P*(a^2*P) := by
        linarith only [congrArg (fun t => t^2) he,congrArg (fun t => 2*b*t) he]
      simpa only [Nat.add_mul_mod_self_left] using congrArg (fun t => t%P) he'
  have hw : P≤2*(z^2%P)+1 := lower hd s (by omega)
  rw [hmod] at hw
  have hh := Nat.mod_le (b^2) P
  rw [add_comm L s,pow_add]
  have hT : 9∣3^L := pow_dvd_pow 3 (show 2≤L by omega)
  have hb : P≤3*b^2 := by omega
  exact interval hT hp ht hb h₁ h₂ he

end DenseGap

namespace DenseGap
variable {L J k s r x y z u n m : ℕ}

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

theorem reflected (hn : 9*3^k<10*y ∧ y<3^k) {j : ℕ}
    (hz : y+z=3^k) (hu : 9*3^j<10*z ∧ z<3^j) :
    y^2/3^(k+j-1)%3=0 ∧ j<k := by
  let P := (3:ℕ)^k
  let Q := (3:ℕ)^j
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



/-- The original square need not exist for these restrictions. -/
structure Shift (L z : ℕ) : Prop where
  length : 6≤L
  digits : Dense L z
  bound : z^2<3^L
  top : 5*3^L≤6*z^2+3

theorem band (h : Shift (2*n) z) :
    9*3^n<10*z ∧ z<3^n := by
  have h1 := h.bound
  have h2 := h.top
  rw [mul_comm 2 n,pow_mul] at h1 h2
  have h3 := h.length
  have hp : 27≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 3≤n by omega)
  constructor
  · by_contra! hl
    nlinarith [Nat.pow_le_pow_left hl 2]
  · by_contra! hl
    exact (not_lt.mpr (Nat.pow_le_pow_left hl 2)) h1

theorem common_low (h : Shift L z) (g : Shift J y) (hl : L=J+2*s) (hs : 0<s)
    (he : z^2%3^k=y^2%3^k) : 4*k≤L+J+2 := by
  have h1 := g.bound
  have h2 := h.top
  have h3 := g.top
  have h4 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show J+1≤L by omega)
  rw [pow_succ] at h4
  have hp : 0<(3:ℕ)^J := by positivity
  have hy : 0<y := by nlinarith
  have hz : y<z := by nlinarith
  rcases separation h.digits h1 h.bound (by omega) hy hz he with hc|⟨n,_,hn,hr⟩
  · exact hc
  have hm : J=2*(n-s) := by omega
  rw [hn] at h
  rw [hm] at g
  obtain ⟨hd,ht⟩ := reflected (band h) hr (band g)
  have hh := h.digits (n+(n-s)-1) (by omega)
  omega

theorem common_high (h : Shift L z) (hj : 6≤J) (hl : L=J+2*s) (hs : 0<s)
    (hr : r≤J) (he : z^2/3^(L-r)=y^2/3^(J-r)) : 4*r<L+J := by
  let d := (3:ℕ)^(L-r)
  have hd : 0<d := by unfold d;positivity
  have hh : z^2/d=(y*3^s)^2/d := by
    change z^2/3^(L-r)=(y*3^s)^2/3^(L-r)
    rw [he,mul_pow,←pow_mul,show L-r=J-r+s*2 by omega,pow_add,
      Nat.mul_div_mul_right _ _ (by positivity)]
  have h1 := Nat.mod_add_div (z^2) d
  have h2 := Nat.mod_add_div ((y*3^s)^2) d
  rw [hh] at h1
  have h3 := Nat.mod_lt (z^2) hd
  have h4 := Nat.mod_lt ((y*3^s)^2) hd
  have ht := distance (a:=y) (c:=d-1) h.digits h.top hs (by omega) (by omega) (by omega)
  have hu := ht.trans_lt (Nat.pow_lt_pow_left (show d-1<d by omega) (by decide : 2≠0))
  unfold d at hu
  rw [←pow_mul] at hu
  by_contra! hn
  exact (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega))) hu

theorem splice (h : Shift L z) (g : Shift J y) (hl : L=J+2*s) (hs : 0<s)
    (hk : k≤J) (hi : z^2/3^(k+2*s)=y^2/3^k) (lo : z^2%3^k=y^2%3^k) :
    J<2*k+s ∧ 2*k≤J+s+1 := by
  have h1 := common_low h g hl hs lo
  have h2 := common_high (y:=y) h g.length hl hs (show J-k≤J by omega)
    (by rw [show L-(J-k)=k+2*s by omega,show J-(J-k)=k by omega];exact hi)
  omega

theorem odd_band (h : Shift (2*n+1) z) :
    79*3^n<50*z ∧ 50*z<87*3^n := by
  have h1 := h.bound
  have h2 := h.top
  have h3 := h.length
  have hp : 27≤(3:ℕ)^n := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 3≤n by omega)
  rw [pow_succ 3 (2*n),mul_comm 2 n,pow_mul] at h1 h2
  constructor
  · by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2]
  · by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2]

theorem multiple {u p i : ℕ} (_hp : 0<p) (hd : p∣u)
    (h1 : i*p<u) : (i+1)*p≤u := by
  obtain ⟨v,hv⟩ := hd
  rw [hv,mul_comm p v] at h1 ⊢
  have := Nat.lt_of_mul_lt_mul_right h1
  exact Nat.mul_le_mul_right p this

theorem no_two (h : Shift (J+2) z) (g : Shift J y) (hk : k≤J)
    (hi : z^2/3^(k+2)=y^2/3^k) (lo : z^2%3^k=y^2%3^k) : False := by
  have hc := splice h g (s:=1) rfl (by decide) hk hi lo
  let n := J/2
  let Q := (3:ℕ)^n
  have hQ : 0<Q := by unfold Q;positivity
  have hh : 3^n∣3^k := pow_dvd_pow _ (show n≤k by unfold n;omega)
  have hlo : z^2%Q=y^2%Q := by
    unfold Q
    rw [←Nat.mod_mod_of_dvd (z^2) hh,lo,Nat.mod_mod_of_dvd _ hh]
  rcases (show J=2*n ∨ J=2*n+1 by unfold n;omega) with hJ|hJ
  · have hs : Shift (2*n) y := hJ ▸ g
    have ht : Shift (2*(n+1)) z := by rw [show 2*(n+1)=J+2 by omega];exact h
    have hy := band hs
    have hz := band ht
    rw [pow_succ] at hz
    change 9*Q<10*y ∧ y<Q at hy
    change 9*(Q*3)<10*z ∧ z<Q*3 at hz
    have hzy : y≤z := by omega
    rcases signs h.digits (by omega) hzy hlo with he|he
    · have ha : 2*Q≤z-y := multiple (i:=1) hQ he (by omega)
      have hb : z-y≤2*Q := by
        by_contra! hn
        have := multiple hQ he hn
        omega
      have hn : k=n := by
        by_contra! hn
        have hv := signs h.digits (by omega) hzy lo
        have hw : 3^(n+1)∣3^k := pow_dvd_pow _ (show n+1≤k by unfold n at *;omega)
        rw [pow_succ] at hw
        rcases hv with hv|hv
        · have := Nat.le_of_dvd (by omega : 0<z-y) (hw.trans hv);omega
        · have := multiple (i:=1) (p:=Q*3) (by omega) (hw.trans hv) (by omega);omega
      rw [hn,pow_add] at hi
      have hv : z^2/(Q*9)=(3*y)^2/(Q*9) := by
        rw [mul_pow,mul_comm (3^2) (y^2),show (3:ℕ)^2=9 by decide,Nat.mul_div_mul_right _ _ (by decide : 0<9)]
        exact hi
      have h₁ := Nat.mod_add_div (z^2) (Q*9)
      have h₂ := Nat.mod_add_div ((3*y)^2) (Q*9)
      rw [hv] at h₁
      have h₃ := Nat.mod_lt (z^2) (by omega : 0<Q*9)
      have h₄ : (3*y)^2+Q*9≤z^2 := by
        have ht1 : 3*y+2≤z := by omega
        nlinarith [Nat.pow_le_pow_left ht1 2]
      omega
    · have := multiple (i:=3) hQ he (by omega)
      omega
  · have hs : Shift (2*n+1) y := hJ ▸ g
    have ht : Shift (2*(n+1)+1) z := by rw [show 2*(n+1)+1=J+2 by omega];exact h
    have hy := odd_band hs
    have hz := odd_band ht
    rw [pow_succ] at hz
    change 79*Q<50*y ∧ 50*y<87*Q at hy
    change 79*(Q*3)<50*z ∧ 50*z<87*(Q*3) at hz
    rcases signs h.digits (by omega) (by omega : y≤z) hlo with he|he
    · have := multiple (i:=3) hQ he (by omega)
      omega
    · have := multiple (i:=6) hQ he (by omega)
      omega

def raised (w : List ℕ) := Nat.ofDigits 3 (w.map (·+1))

theorem shifted {w : List ℕ} (hb : 6≤w.length)
    (ht : w.getLast?=some 1) (hd : ∀ d∈w,d≤1) (hy : raised w=z^2) :
    Shift w.length z := by
  unfold raised at hy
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
  have hm := inputs hd
  have hg := inc_digits hd
  rw [hy] at hm hg
  have hv : 3^w.length≤3*Nat.ofDigits 3 w := by
    apply le_trans _ (Nat.mul_le_mul_left 3 hh)
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤w.length)]
  exact ⟨hb,hg,by omega,by omega⟩

theorem word_blocks {w : List ℕ} (hb : 6≤w.length)
    (ht : w.getLast?=some 1) (hd : ∀ d∈w,d≤1) (hy : raised w=z^2) :
    (∀ k y, 0<k → k<w.length → raised w%3^k=y^2 →
      3*k≤w.length+2 ∨ w.length=2*k ∧ z+y=3^k) ∧
    (∀ s a, 0<s → 3*s≤w.length →
      raised w/3^(2*s)≠a^2 ∧ raised w/3^(2*s)+1≠a^2) ∧
    (∀ s a c, 0<s → s+4≤w.length →
      raised w≤(a*3^s)^2+c → (a*3^s)^2≤raised w+c → 3^(w.length+s)≤c^2) := by
  have h := shifted hb ht hd hy
  have hu := h.top
  have hp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hb
  rw [hy]
  exact ⟨fun _ _ hk hl he => suffix h.digits h.bound hk hl he,
    fun _ _ hs hl => canonical_front h.digits hs hl (by omega),
    fun _ _ _ hs hl h1 h2 => distance h.digits h.top hs hl h1 h2⟩

def Good (w : List ℕ) : Prop :=
  6≤w.length ∧ w.getLast?=some 1 ∧ (∀ d∈w,d≤1) ∧ IsSquare (raised w)

theorem good_shift {w : List ℕ} (h : Good w) :
    ∃ z, raised w=z^2 ∧ Shift w.length z := by
  obtain ⟨hb,ht,hd,z,hz⟩ := h
  rw [←sq] at hz
  exact ⟨z,hz,shifted hb ht hd hz⟩

theorem split_word {p q : List ℕ} (hp : ∀ d∈p,d≤1) :
    raised (p++q)/3^p.length=raised q ∧ raised (p++q)%3^p.length=raised p := by
  have hh := inputs hp
  change 2*raised p+1=2*Nat.ofDigits 3 p+3^p.length ∧ _ at hh
  have ht : raised p<3^p.length := by omega
  rw [show raised (p++q)=raised p+3^p.length*raised q by
    unfold raised;rw [List.map_append,Nat.ofDigits_append,List.length_map],
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ht,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,zero_add]
  exact ⟨rfl,rfl⟩

/-- Any contiguous deletion of an even positive number of trits is constrained
at both ends. A deletion of two trits is impossible. No original square is required. -/
theorem deletion {p b q : List ℕ} (hs : 0<s) (hb : b.length=2*s)
    (h : Good (p++b++q)) (g : Good (p++q)) :
    2≤s ∧ q.length<p.length+s ∧ p.length≤q.length+s+1 := by
  obtain ⟨z,hz,h1⟩ := good_shift h
  obtain ⟨y,hy,g1⟩ := good_shift g
  have h2 : ∀ d∈p++b,d≤1 := fun d hd => h.2.2.1 d (List.mem_append_left q hd)
  have h3 : ∀ d∈p,d≤1 := fun d hd => g.2.2.1 d (List.mem_append_left q hd)
  have h4 := split_word (q:=q) h2
  have h5 := split_word (q:=q) h3
  have h6 := split_word (q:=b++q) h3
  rw [hz,List.length_append,hb] at h4
  rw [hy] at h5
  rw [←List.append_assoc,hz] at h6
  rw [List.length_append,List.length_append,hb,add_right_comm] at h1
  rw [List.length_append] at g1
  have hi := h4.1.trans h5.1.symm
  have lo := h6.2.trans h5.2.symm
  have hc := splice h1 g1 rfl hs (by omega) hi lo
  refine ⟨?_,by omega,by omega⟩
  by_contra! hn
  have : s=1 := by omega
  subst s
  exact no_two h1 g1 (by omega) hi lo

-- A counterexample to dropping the middle exception, already with leading trit 2.
example : Shift 14 2144 ∧ 2144^2%3^7=43^2 ∧ 2144+43=3^7 := by
  refine ⟨⟨by decide,?_,by decide,by decide⟩,by decide,by decide⟩
  unfold Dense
  decide +kernel

-- The critical prefix case for a noncanonical shift, with P=9 and a=2.
example : Dense 6 20 ∧ 20^2/3^4=2^2 ∧ 20=2*(3^2+1) := by
  unfold Dense
  decide +kernel

-- A genuine square-difference window that fails the nonzero trit test.
example : 2*6541^2+1=2*4611^2+3^16 ∧ 6541^2/3^6%3=0 := by decide +kernel

end DenseGap

#print axioms DenseGap.Dense
#print axioms DenseGap.lower
#print axioms DenseGap.step
#print axioms DenseGap.positive_gap
#print axioms DenseGap.negative_gap
#print axioms DenseGap.length_pos
#print axioms DenseGap.signs
#print axioms DenseGap.small
#print axioms DenseGap.reflect
#print axioms DenseGap.separation
#print axioms DenseGap.suffix
#print axioms DenseGap.close_pair
#print axioms DenseGap.positive_front
#print axioms DenseGap.negative_front
#print axioms DenseGap.front
#print axioms DenseGap.canonical_front
#print axioms DenseGap.interval
#print axioms DenseGap.distance
#print axioms DenseGap.forbidden
#print axioms DenseGap.reflected
#print axioms DenseGap.inputs
#print axioms DenseGap.inc_digits
#print axioms DenseGap.Shift
#print axioms DenseGap.band
#print axioms DenseGap.common_low
#print axioms DenseGap.common_high
#print axioms DenseGap.splice
#print axioms DenseGap.odd_band
#print axioms DenseGap.multiple
#print axioms DenseGap.no_two
#print axioms DenseGap.raised
#print axioms DenseGap.shifted
#print axioms DenseGap.word_blocks
#print axioms DenseGap.Good
#print axioms DenseGap.good_shift
#print axioms DenseGap.split_word
#print axioms DenseGap.deletion
