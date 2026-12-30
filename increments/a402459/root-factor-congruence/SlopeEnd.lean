import SlopeSquare

namespace TwoPowers

theorem exact_tail {t L x : ℕ} (ht : 0<t) (hh : 2*x^2<3^L) (hl : 3^L≤3*x^2)
    (hg : 3^L ∣ 8*(1+3^t)*x^2+(3^t)^2) : 2*t<L ∧ 3^t∣x := by
  have hk : 3^(min (2*t) L)∣(3^t)^2 := by
    rw [←pow_mul,mul_comm t]
    exact pow_dvd_pow _ (min_le_left _ _)
  have hd := (Nat.dvd_add_left hk).mp ((pow_dvd_pow 3 (min_le_right (2*t) L)).trans hg)
  have hc : Nat.Coprime 3 (8*(1+3^t)) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have := dvd_pow_self 3 ht.ne'
    rcases Nat.prime_three.dvd_mul.mp h with h|h <;> omega
  have hd' := (hc.pow_left _).dvd_of_dvd_mul_left hd
  have hp : 0<3^L := by positivity
  have hb := Nat.le_of_dvd (by omega : 0<x^2) hd'
  have ht' : 2*t<L := by
    by_contra! hn
    rw [min_eq_right hn] at hb
    omega
  rw [min_eq_left ht'.le,mul_comm 2 t,pow_mul] at hd'
  exact ⟨ht',(Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp hd'⟩

theorem odd_lift {N V : ℕ} (_hp : 0<N) (hN : N%2=1) (hv : V%2=1) (h : N∣V)
    (hl : N<V) (hu : V<5*N) : V=3*N := by
  obtain ⟨a,ha⟩ := h
  have h1 : 1<a := by
    by_contra! hh
    have := Nat.mul_le_mul_left N hh
    omega
  have h2 : a<5 := by
    by_contra! hh
    have := Nat.mul_le_mul_left N hh
    omega
  have ha3 : a=3 := by
    rw [ha,Nat.mul_mod,hN,one_mul,Nat.mod_mod] at hv
    omega
  rw [ha,ha3,mul_comm]

theorem no_middle {N T X : ℕ} (hl : N≤3*X) (hh : 2*X<N) (hT : 1≤T)
    (h3 : 3*T^3≤N) (h4 : N∣T^4) (hw : T^2∣X) (ho : T%2=1) (hN : N%2=1)
    (hg : N∣8*(1+T)*X+T^2) : False := by
  obtain ⟨z,hz⟩ := hw
  have he : N∣(8*X+T^2)-T^3 := by
    have hX : N∣8*T^2*X := by
      rw [hz,show 8*T^2*(T^2*z)=T^4*(8*z) by ring]
      exact dvd_mul_of_dvd_left h4 _
    let C := 8*T*X+8*T^2*X
    have h1 : N∣(8*X+T^2)+C := by
      rw [show (8*X+T^2)+C=8*(1+T)*X+T^2+8*T^2*X by unfold C;ring]
      exact dvd_add hg hX
    have h2 : N∣T^3+C := by
      rw [show T^3+C=(8*(1+T)*X+T^2)*T by unfold C;ring]
      exact dvd_mul_of_dvd_left hg _
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub h1 h2
  have he2 : T^2≤T^3 := by exact Nat.pow_le_pow_right hT (by decide)
  obtain ⟨a,ha⟩ := he
  have h1 : 2<a := by
    by_contra! hd
    have := Nat.mul_le_mul_left N hd
    omega
  have h2 : a<4 := by
    by_contra! hd
    have := Nat.mul_le_mul_left N hd
    omega
  rw [show a=3 by omega] at ha
  have hT2 : T^2%2=1 := by rw [Nat.pow_mod,ho]
  have hT3 : T^3%2=1 := by rw [Nat.pow_mod,ho]
  omega

theorem central_end {t L x y : ℕ} (ht : 0<t) (he : 2*y^2+1=2*x^2+3^L)
    (hl : 3^L≤3*x^2) (hh : 2*x^2<3^L)
    (hg : 3^L ∣ 8*(1+3^t)*x^2+(3^t)^2) : 4*t+1<L := by
  obtain ⟨ht',hd⟩ := exact_tail ht hh hl hg
  let T := 3^t
  let N := 3^L
  have hN : N%2=1 := by unfold N; rw [Nat.pow_mod];simp
  have ho : T%2=1 := by unfold T; rw [Nat.pow_mod];simp
  have hp : 0<N := by unfold N;positivity
  have hT : 3≤T := by simpa [T] using Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) ht
  have hsize : 3*T^2 ≤ N := by
    have h := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) ht'
    rw [Nat.succ_eq_add_one,pow_succ',mul_comm 2 t,pow_mul] at h
    exact h
  have hs : N∣8*(1+T)*x^2+T^2 := hg
  have hd' : T^2∣x^2 := pow_dvd_pow_of_dvd hd 2
  change N≤3*x^2 at hl
  change 2*x^2<N at hh
  have h3 : 3*t<L := by
    by_contra! h
    have ht3 : N∣T^3 := by
      unfold T N;rw [←pow_mul,mul_comm t];exact pow_dvd_pow _ h
    have dd : N∣8*T*x^2 := by
      obtain ⟨a,ha⟩ := hd'
      rw [ha,show 8*T*(T^2*a)=T^3*(8*a) by ring]
      exact dvd_mul_of_dvd_left ht3 _
    rw [show 8*(1+T)*x^2+T^2=8*T*x^2+(8*x^2+T^2) by ring] at hs
    have hv : (8*x^2+T^2)%2=1 := by
      have : T^2%2=1 := by rw [Nat.pow_mod,ho]
      omega
    have hh' := odd_lift hp hN hv ((Nat.dvd_add_right dd).mp hs) (by omega) (by omega)
    exact square_gap ht' he hh' hd
  have h4 : 4*t<L := by
    by_contra! h
    have ht4 : N∣T^4 := by
      unfold T N;rw [←pow_mul,mul_comm t];exact pow_dvd_pow _ h
    have ht3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h3
    rw [Nat.succ_eq_add_one,pow_succ',mul_comm 3 t,pow_mul] at ht3
    exact no_middle hl hh (by omega : 1≤T) ht3 ht4 hd' ho hN hs
  by_contra! h
  have heN : N=3*T^4 := by unfold T N; rw [show L=4*t+1 by omega,pow_succ',mul_comm 4 t,pow_mul]
  have h5 : N∣T^5 := by unfold N T;rw [←pow_mul,mul_comm t]; exact pow_dvd_pow _ (by omega)
  have hx : N∣8*T^3*x^2 := by
    obtain ⟨z,hz⟩ := hd'
    rw [hz,show 8*T^3*(T^2*z)=T^5*(8*z) by ring]
    exact dvd_mul_of_dvd_left h5 _
  have htop : N∣(8*x^2+T^2+T^4)-T^3 := by
    have hdiv := dvd_mul_of_dvd_left hs (1+T^2)
    have hsub := dvd_mul_of_dvd_left hs T
    let C := 8*T*x^2+8*T^2*x^2
    rw [show (8*(1+T)*x^2+T^2)*(1+T^2)=8*T^3*x^2+((8*x^2+T^2+T^4)+C) by
      unfold C;ring] at hdiv
    rw [show (8*(1+T)*x^2+T^2)*T=T^3+C by unfold C;ring] at hsub
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub ((Nat.dvd_add_right hx).mp hdiv) hsub
  have h23 : T^2≤T^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h34 : T^3≤T^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hodd : ((8*x^2+T^2+T^4)-T^3)%2=1 := by
    have ha : T^2%2=1 := by rw [Nat.pow_mod,ho]
    have hb : T^3%2=1 := by rw [Nat.pow_mod,ho]
    have hc : T^4%2=1 := by rw [Nat.pow_mod,ho]
    omega
  have hv := odd_lift hp hN hodd htop (by omega) (by omega)
  obtain ⟨z,hz⟩ := hd
  change x=T*z at hz
  rw [hz,mul_pow] at hv
  have hx' : 8*z^2+1=8*T^2+T := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<T^2 by positivity)
    have hhh : 8*(T^2*z^2)+T^2+T^4=3*N+T^3 := by omega
    linarith only [hhh,heN]
  rcases le_or_gt z T with hz'|hz'
  · nlinarith only [hx',Nat.pow_le_pow_left hz' 2,hT]
  · nlinarith only [hx',Nat.pow_le_pow_left hz' 2,hT]

end TwoPowers
