import SlopeBase

namespace TwoPowers

theorem small_power {t : ℕ} (ht : 0<t) : 3≤(3:ℤ)^t ∧ 3 ∣ (3:ℤ)^t := by
  exact ⟨by exact_mod_cast (show 3≤(3:ℕ)^t by simpa using Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) ht),dvd_pow_self _ ht.ne'⟩

theorem level (t w : ℕ) (ht : 0<t) (_hw : 0<w)
    (X : ℕ) (h : legal (2*t+(t+w+1)) X)
    (hm : (3:ℤ)^(2*t+(t+w+1)) ∣ test (3^t) (3^w) X)
    {k : ℕ} (hk : k≤t+w+1) {C : ℤ}
    (hc : 8 ∣ C) (h0 : 4*(3:ℤ)^k ≤ C) (hu : C < 8*(3:ℤ)^k)
    (he : (3:ℤ)^k ∣ (1+3^t)*(1+3^t*3^w)*C+(3^w-1)^2) : False := by
  have hl : 2*t+k≤2*t+(t+w+1) := by omega
  exact forbid ht hc h0 hu he ((pow_dvd_pow 3 hl).trans hm) (h _ hl)

theorem smaller {t w X : ℕ} (ht : 0<t) (hw : 0<w) (hlt : w<t)
    (h : legal (2*t+(t+w+1)) X)
    (hm : (3:ℤ)^(2*t+(t+w+1)) ∣ test (3^t) (3^w) X) : False := by
  let T := (3:ℤ)^t
  let W := (3:ℤ)^w
  have hw3 : 3≤W := (small_power hw).1
  have htw : W<T := by
    unfold W T
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) hlt)
  obtain ⟨b,hb⟩ := (small_power hw).2
  obtain ⟨a,ha⟩ := factor hlt
  change T=3*W*a at ha
  change W=3*b at hb
  rcases parity w with h1|h1
  · apply level t w ht hw X h hm (k:=w+1) (C:=17*W-1) (by omega)
    · have hw8 : W%8=1 := h1.2
      omega
    · rw [pow_succ]; change 4*(W*3) ≤ _; omega
    · rw [pow_succ]; change _ < 8*(W*3); omega
    · rw [pow_succ]
      refine ⟨5+b+a*(1+W+T*W)*(17*W-1),?_⟩
      change (1+T)*(1+T*W)*(17*W-1)+(W-1)^2= W*3*_
      linear_combination (1+W+T*W)*(17*W-1)*ha + W*hb
  · let C := 17*T*W+T-(W-1)^2
    obtain ⟨d,hd⟩ := (small_power ht).2
    change T=3*d at hd
    apply level t w ht hw X h hm (k:=t+w+1) (C:=C) le_rfl
    · have hw8 : W%8=3 := h1.2
      have ht8 : T%8=1 ∨ T%8=3 := (parity t).imp And.right And.right
      obtain ⟨e,he⟩ : ∃ e : ℤ, W=8*e+3 := ⟨W/8,by omega⟩
      obtain ⟨f,hf⟩ : ∃ f : ℤ, T=2*f+1 := ⟨T/2,by omega⟩
      exact ⟨17*T*e+13*f+6-8*e^2-4*e,by unfold C; rw [he,hf];ring⟩
    · rw [pow_succ,pow_add]
      change 4*(T*W*3) ≤ _
      unfold C
      nlinarith
    · rw [pow_succ,pow_add]
      change _ < 8*(T*W*3)
      unfold C
      nlinarith
    · rw [pow_succ,pow_add]
      refine ⟨6+17*d*(1+W+T*W)+a*(1+W+T*W)+b*(1-W)-d*(W-1)^2,?_⟩
      change (1+T)*(1+T*W)*C+(W-1)^2=T*W*3*_
      unfold C
      linear_combination T*(1+W+T*W)*ha + T*W*(1-W)*hb +
        T*W*(17*(1+W+T*W)-(W-1)^2)*hd

theorem larger_odd {t w X : ℕ} (ht : 0<t) (hw : 0<w) (hlt : t<w)
    (ho : (3:ℤ)^t%8=3) (h : legal (2*t+(t+w+1)) X)
    (hm : (3:ℤ)^(2*t+(t+w+1)) ∣ test (3^t) (3^w) X) : False := by
  let T := (3:ℤ)^t
  let W := (3:ℤ)^w
  have ht3 : 3≤T := (small_power ht).1
  obtain ⟨b,hb⟩ := (small_power ht).2
  obtain ⟨a,ha⟩ := factor hlt
  change W=3*T*a at ha
  change T=3*b at hb
  apply level t w ht hw X h hm (k:=t+1) (C:=19*T-1) (by omega)
  · change T%8=3 at ho
    omega
  · rw [pow_succ]; change 4*(T*3) ≤ _;omega
  · rw [pow_succ]; change _ < 8*(T*3);omega
  · rw [pow_succ]
    refine ⟨6+19*b+a*(W-2+T*(1+T)*(19*T-1)),?_⟩
    change (1+T)*(1+T*W)*(19*T-1)+(W-1)^2=T*3*_
    linear_combination 19*T*hb+(W-2+T*(1+T)*(19*T-1))*ha

end TwoPowers
