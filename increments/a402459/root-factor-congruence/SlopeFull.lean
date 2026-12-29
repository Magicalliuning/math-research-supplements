import SlopeMain

namespace TwoPowers

/-- ε=±1 selects a sign of the original root. -/
def form (t u x y : ℕ) (ε : ℤ) :=
  ((3:ℤ)^u-3^t)*y+ε*(3^u+3^t+2)*(x:ℤ)

structure Window (L x y : ℕ) : Prop where
  eq : 2*y^2+1=2*x^2+3^L
  low : 3^L≤3*x^2
  high : 2*x^2<3^L
  clean : legal L (x^2)

theorem Window.all {L x y : ℕ} (h : Window L x y) (n : ℕ) : legal n (x^2) := by
  intro i _
  rcases le_or_gt i L with hi|hi
  · exact h.clean i hi
  have hm := Nat.pow_le_pow_right (by decide : 0< (3:ℕ)) hi.le
  have := h.high
  rw [Nat.mod_eq_of_lt (by omega : x^2<3^i)]
  omega

theorem form_to_test {L x y t w m : ℕ} {ε : ℤ} (hs : 2*y^2+1=2*x^2+3^L)
    (he : ε=1 ∨ ε= -1) (ht : t≤m) (hl : m≤L)
    (hf : (3:ℤ)^m ∣ form t (t+w) x y ε) :
    (3:ℤ)^(t+m) ∣ test (3^t) (3^w) (x^2:ℕ) := by
  have ht1 := (pow_dvd_pow (3:ℤ) ht).trans hf
  have hsum : (3:ℤ)^t ∣ form t (t+w) x y ε + form t (t+w) x y (-ε) := by
    refine ⟨2*(3^w-1)*y,?_⟩
    unfold form
    rw [pow_add]
    ring
  have ht2 := (dvd_add_right ht1).mp hsum
  have hp : (3:ℤ)^(t+m) ∣ product t (t+w) x y := by
    rw [pow_add]
    have hadd := mul_dvd_mul ht2 hf
    have hz : product t (t+w) x y =
        form t (t+w) x y (-ε)*form t (t+w) x y ε := by
      unfold product form
      rcases he with rfl|rfl <;> ring
    rw [hz]
    exact hadd
  have hq : (3:ℤ)^(t+m) ∣ ((3:ℤ)^(t+w)-3^t)^2*3^L := by
    rw [pow_add]
    exact mul_dvd_mul (dvd_pow (dvd_sub (pow_dvd_pow _ (by omega)) dvd_rfl) (by decide))
      (pow_dvd_pow _ hl)
  rw [←identity hs] at hq
  exact (dvd_add_right (dvd_mul_of_dvd_right hp 2)).mp hq

theorem short_class {L x y t u : ℕ} {ε : ℤ} (h : Window L x y)
    (he : ε=1 ∨ ε= -1) (ht : 0<t) (hu : t<u) (hl : t+u<L)
    (hf : (3:ℤ)^(t+u+1) ∣ form t u x y ε) :
    u=2*t ∧ t%2=1 ∧ 4*t+1<L ∧
      8*((x^2%3^(4*t+1):ℕ):ℤ)=((3:ℤ)^t)^2*(3*3^t-1) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hu.le
  have hm := form_to_test h.eq he (by omega) hl hf
  rw [show t+(t+(t+w)+1) = 2*t+(t+w+1) by omega] at hm
  obtain ⟨hh,ho,hv⟩ := classification ht (show 0<w by omega) (h.all _) hm
  subst w
  rw [show 2*t+(t+t+1)=4*t+1 by omega] at hv
  refine ⟨by omega,ho,?_,hv⟩
  by_contra! hs
  have hx : x^2 < 3^(4*t+1) :=
    lt_of_lt_of_le (by have := h.high; omega : x^2<3^L)
      (Nat.pow_le_pow_right (by decide) hs)
  rw [Nat.mod_eq_of_lt hx] at hv
  have hf' : 3^(3*t)≤x^2 := by
    have := h.low
    have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 3*t+1≤L by omega)
    rw [pow_succ] at hh
    omega
  rw [mul_comm 3 t,pow_mul] at hf'
  have hxx : ((3:ℤ)^t)^3 ≤ ((x^2:ℕ):ℤ) := by exact_mod_cast hf'
  linarith only [hxx,hv,show 0<((3:ℤ)^t)^3 by positivity,sq_nonneg ((3:ℤ)^t)]

theorem even_small {L : ℕ} {z : ℤ} (hd : (3:ℤ)^L ∣ z) (ha : 2∣z)
    (hb : |z|<2*(3:ℤ)^L) : z=0 := by
  obtain ⟨q,rfl⟩ := hd
  have h3 : (3:ℤ)^L%2=1 := by rcases parity L with h|h <;> omega
  have hv : |q|<2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0<(3:ℤ)^L),mul_comm 2] at hb
    exact lt_of_mul_lt_mul_left hb (by positivity)
  rw [abs_lt] at hv
  rcases (by omega : q= -1 ∨ q=0 ∨ q=1) with rfl|rfl|rfl <;> simp only [mul_neg, mul_one,mul_zero] at * <;> omega

theorem big_scale {L x y t : ℕ} {ε : ℤ} (h : Window L x y)
    (he : ε=1 ∨ ε= -1) (ht : 0<t) (ho : t%2=1) (hl : 4*t+1<L)
    (hf : (3:ℤ)^L ∣ form t (2*t) x y ε) : False := by
  let T := (3:ℤ)^t
  have hp : 3≤T := (small_power ht).1
  have hpow : (3:ℤ)^(2*t)=T^2 := by unfold T;rw [mul_comm 2 t,pow_mul]
  have hw : 3^(4*t+1)≤ (3:ℕ)^L := Nat.pow_le_pow_right (by decide) hl.le
  rw [pow_succ,mul_comm 4 t,pow_mul] at hw
  have hh : 3*T^4 ≤ (3:ℤ)^L := by
    rw [mul_comm]
    unfold T
    exact_mod_cast hw
  have hx : 2*(x:ℤ)^2 < 3^L := by exact_mod_cast h.high
  have hy : (y:ℤ)^2 < 3^L := by
    exact_mod_cast (show y^2<3^L by have := h.high;have := h.eq;omega)
  have xx : (T^2+1)*(x:ℤ) < 3^L := by
    have hh' : (T^2+1)^2 < 3*T^4 := by
      have hsq : 9≤T^2 := by nlinarith
      nlinarith only [hsq,mul_le_mul_of_nonneg_right hsq (sq_nonneg T)]
    by_contra! hn
    nlinarith only [sq_nonneg (T^2+1-(x:ℤ)),hh',hh,hx,hn,sq_nonneg (x:ℤ)]
  have yy : (T^2+1)*(y:ℤ) < 3^L := by
    have hh' : (T^2+1)^2 < 3*T^4 := by
      have hsq : 9≤T^2 := by nlinarith
      nlinarith only [hsq,mul_le_mul_of_nonneg_right hsq (sq_nonneg T)]
    nlinarith only [sq_nonneg (T^2+1-(y:ℤ)),hh',hh,hy]
  have heq : 2*(y:ℤ)^2+1=2*(x:ℤ)^2+3^L := by exact_mod_cast h.eq
  have hxy : (x:ℤ)≤y := by nlinarith [h.high]
  have ev : 2∣form t (2*t) x y ε := by
    have hh : T%8=3 := by
      rcases parity t with h|h <;> unfold T <;> omega
    unfold form
    rw [hpow]
    change 2 ∣ (T^2-T)*y+ε*(T^2+T+2)*x
    apply dvd_add <;> apply dvd_mul_of_dvd_left
    · obtain ⟨q,hq⟩ : ∃ q, T=2*q+1 := ⟨T/2,by omega⟩
      exact ⟨2*q^2+q,by rw [hq];ring⟩
    · apply dvd_mul_of_dvd_right
      obtain ⟨q,hq⟩ : ∃ q, T=2*q+1 := ⟨T/2,by omega⟩
      exact ⟨2*q^2+3*q+2,by rw [hq];ring⟩
  have hh0 : |form t (2*t) x y ε| < 2*(3:ℤ)^L := by
    unfold form
    rw [hpow]
    have h1 : 0≤(T^2-T)*(y:ℤ) := mul_nonneg (by nlinarith) (by omega)
    have h2 : 0≤(T^2+T+2)*(x:ℤ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hxy (by omega : 0≤T+1)
    rw [abs_lt]
    rcases he with rfl|rfl <;> constructor <;> linarith only [xx,yy,h1,h2,h3,show 0<(3:ℤ)^L by positivity]
  have hz := even_small hf ev hh0
  unfold form at hz
  rw [hpow] at hz
  have hl' : (3:ℤ)^L ≤ 3*(x:ℤ)^2 := by exact_mod_cast h.low
  have hL : 9≤(3:ℤ)^L := by
    have hsq : 9≤T^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg T)]
  have hratio : (T^2-T)^2*(y:ℤ)^2=(T^2+T+2)^2*(x:ℤ)^2 := by
    have hp' : (T^2-T)*(y:ℤ) = -ε*(T^2+T+2)*x := by linarith only [hz]
    rcases he with rfl|rfl <;> linarith only [congrArg (fun z => z^2) hp']
  rcases (by omega : t=1 ∨ 2≤t) with htt|htt
  · subst t
    unfold T at hratio
    norm_num at hratio
    linarith
  have hh9 : 9≤T := by
    unfold T
    exact_mod_cast (show 9≤(3:ℕ)^t from Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) htt)
  have hr : 3*(y:ℤ)^2 ≥ 5*(x:ℤ)^2 := by omega
  have ht' : 3*(T^2+T+2)^2 < 5*(T^2-T)^2 := by
    have hsq : 9*T≤T^2 := by nlinarith
    have hhi := mul_le_mul_of_nonneg_right hsq (sq_nonneg T)
    have hhi' := mul_le_mul_of_nonneg_right hsq (by omega : 0≤T)
    linarith only [hh9,hsq,hhi,hhi']
  linarith only [hratio,mul_le_mul_of_nonneg_left hr (sq_nonneg (T^2-T)),
    mul_lt_mul_of_pos_right ht' (by omega : 0<(x:ℤ)^2)]

end TwoPowers
