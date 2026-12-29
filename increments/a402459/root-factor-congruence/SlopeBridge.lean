import SlopeEnd
import SlopeFull

namespace TwoPowers

theorem unfold_linear {L x y t u : ℕ} {ε : ℤ} (hs : 2*y^2+1=2*x^2+3^L)
    (he : ε=1 ∨ ε= -1) (hu : t<u) (hl : L≤t+u)
    (hf : (3:ℤ)^L ∣ form t u x y ε) :
    3^L ∣ 8*(1+3^t)*x^2+(3^t)^2 := by
  let N := (3:ℤ)^L
  let T := (3:ℤ)^t
  let U := (3:ℤ)^u
  have hu1 : N∣U*T := by
    unfold T U N
    rw [←pow_add]
    exact pow_dvd_pow _ (by omega)
  have hu2 : N∣U^2 := by
    unfold U N
    rw [←pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hf1 : N∣8*(1+T)*(1+U)*(x:ℤ)^2+(U-T)^2 := by
    have hg : N∣product t u x y := by
      unfold form at hf
      unfold product
      rcases he with rfl|rfl
      · rw [one_mul] at hf
        exact dvd_mul_of_dvd_right hf _
      · rw [neg_one_mul,neg_mul,←sub_eq_add_neg] at hf
        exact dvd_mul_of_dvd_left hf _
    obtain ⟨z,hz⟩ := hg
    have hh : 2*(y:ℤ)^2+1 = 2*(x:ℤ)^2+N := by unfold N;exact_mod_cast hs
    unfold product at hz
    change ((U-T)*(y:ℤ)-(U+T+2)*x)*((U-T)*(y:ℤ)+(U+T+2)*x) = N*z at hz
    refine ⟨(U-T)^2-2*z,?_⟩
    linear_combination (U-T)^2*hh - 2*hz
  have h1 : N∣8*(1+T)*(x:ℤ)^2+T^2 := by
    obtain ⟨d,hd⟩ := hf1
    obtain ⟨a,ha⟩ := hu1
    obtain ⟨b,hb⟩ := hu2
    refine ⟨(1-U)*d + b*(8*(1+T)*(x:ℤ)^2+U-1)+a*(2-2*U+T),?_⟩
    linear_combination (1-U)*hd + (8*(1+T)*(x:ℤ)^2+U-1)*hb + (2-2*U+T)*ha
  unfold N T at h1
  exact_mod_cast h1

theorem late {L x y t u : ℕ} {ε : ℤ} (h : Window L x y)
    (he : ε=1 ∨ ε= -1) (ht : 0<t) (hu : t<u) (hl : L≤t+u)
    (hf : (3:ℤ)^L ∣ form t u x y ε) : False := by
  have hg := unfold_linear h.eq he hu hl hf
  have hw := central_end ht h.eq h.low h.high hg
  let N := (3:ℤ)^L
  let T := (3:ℤ)^t
  have ht3 : 3 ≤ T := (small_power ht).1
  have hsize : 9*T^4 ≤ N := by
    have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 4*t+2≤L by omega)
    rw [pow_add,mul_comm 4 t,pow_mul,mul_comm] at hh
    unfold N T
    exact_mod_cast hh
  have hxy : 2*(y:ℤ)^2+1 = 2*(x:ℤ)^2+N := by unfold N;exact_mod_cast h.eq
  have hx : 2*(x:ℤ)^2<N := by unfold N;exact_mod_cast h.high
  have hy : (y:ℤ)^2<N := by omega
  have hx' : N ≤ 3*(x:ℤ)^2 := by unfold N;exact_mod_cast h.low
  have hx0 : 0<(x:ℤ)^2 := by
    have : 0<N := by unfold N;positivity
    omega
  have hb : (T*(T+2))^2 < N := by
    have hh : T+2 < 3*T := by omega
    have hc : (T+2)^2 < (3*T)^2 := by nlinarith
    linarith only [hsize,mul_lt_mul_of_pos_left hc (by positivity : 0<T^2)]
  have hd : N ∣ T*(-T*y+ε*(T+2)*x) := by
    have hd : N ∣ T*(3:ℤ)^u := by unfold N T;rw [← pow_add];exact pow_dvd_pow _ hl
    obtain ⟨a,ha⟩ := hd
    obtain ⟨b,hb⟩ := hf
    change ((3:ℤ)^u-T)*y+ε*(3^u+T+2)*x=N*b at hb
    refine ⟨T*b-a*((y:ℤ)+ε*x),?_⟩
    linear_combination T*hb-((y:ℤ)+ε*x)*ha
  have hz : |T*(-T*y+ε*(T+2)*x)| < N := by
    have h1 : T*(T+2)*(x:ℤ) < N := by
      linarith only [hb,hx,hx0,sq_nonneg (T*(T+2)-(x:ℤ))]
    have h2 : T*(T+2)*(y:ℤ) < N := by
      linarith only [hb,hy,sq_nonneg (T*(T+2)-(y:ℤ))]
    have h3 : (x:ℤ)≤y := by nlinarith only [hxy,hx,hx0,Int.natCast_nonneg y,Int.natCast_nonneg x]
    have h4 : T*(2*T+2)*(y:ℤ)<N := by
      have hc : (T*(2*T+2))^2 < N := by
        have hh : (2*T+2)^2 < (3*T)^2 := by nlinarith
        linarith only [hsize,mul_lt_mul_of_pos_left hh (by positivity : 0<T^2)]
      linarith only [hy,hc,sq_nonneg (T*(2*T+2)-(y:ℤ))]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0≤T*(T+2))
    rw [abs_lt]
    rcases he with rfl|rfl <;> constructor <;>
      linarith only [h1,h2,h4,h5,show 0≤T*(x:ℤ) by positivity,
        show 0≤T^2*(y:ℤ) by positivity,show 0≤T*(y:ℤ) by positivity,
        show 0≤T^2*(x:ℤ) by positivity,show 0<N by unfold N;positivity]
  have hzero : T*(-T*y+ε*(T+2)*x)=0 := by
    by_contra hn
    exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd))
  have hh := (mul_eq_zero.mp hzero).resolve_left (by omega)
  have hr : T^2*(y:ℤ)^2=(T+2)^2*(x:ℤ)^2 := by
    have h' : T*(y:ℤ)=ε*(T+2)*x := by linarith only [hh]
    rcases he with rfl|rfl <;> linarith only [congrArg (fun z => z^2) h']
  rcases (by omega : t=1 ∨ 2≤t) with h1|h1
  · have ht1 : T=3 := by unfold T;rw [h1];rfl
    rw [ht1] at hr
    linarith only [hr,hx',hxy,hx0]
  · have ht9 : 9≤T := by
      unfold T; exact_mod_cast (show 9≤(3:ℕ)^t from Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h1)
    have hp : (T+2)^2<2*T^2 := by nlinarith
    have hs : 2*(x:ℤ)^2≤(y:ℤ)^2 := by omega
    linarith only [hr,mul_lt_mul_of_pos_right hp hx0,
      mul_le_mul_of_nonneg_left hs (sq_nonneg T)]

theorem no_form {L x y t u : ℕ} {ε : ℤ} (h : Window L x y)
    (he : ε=1 ∨ ε= -1) (ht : 0<t) (hu : t<u) :
    ¬(3:ℤ)^L ∣ form t u x y ε := by
  intro hf
  rcases lt_or_ge (t+u) L with hl|hl
  · obtain ⟨hu',ho,hw,_⟩ := short_class h he ht hu hl ((pow_dvd_pow 3 hl).trans hf)
    rw [hu'] at hf
    exact big_scale h he ht ho hw hf
  · exact late h he ht hu hl hf

end TwoPowers
