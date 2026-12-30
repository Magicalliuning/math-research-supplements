import ThreeParts

namespace TernaryGap

def Side (t : ℕ) (D : ℤ) : Prop := D=(3:ℤ)^t-1 ∨ D=(3:ℤ)^t+1

/-- A signed remainder, with its sign retained. -/
def Near (y t : ℕ) (D p : ℤ) : Prop :=
  Side t D ∧ |p| < (3:ℤ)^t ∧ ((3:ℤ)^t)^3 ∣ D*y-p

theorem three_le {t : ℕ} (ht : 0<t) : (3:ℤ) ≤ 3^t := by
  exact_mod_cast (show (3:ℕ) ≤ 3^t by simpa using Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) ht)

theorem Side.even {t : ℕ} {D : ℤ} (hd : Side t D) : ∃ d : ℤ, D=2*d := by
  have h : ∃ a : ℤ, (3:ℤ)^t=2*a+1 := by
    clear hd
    induction t with
    | zero => exact ⟨0,by norm_num⟩
    | succ t ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨3*a+1,by rw [pow_succ,ha]; ring⟩
  obtain ⟨a,ha⟩ := h
  rcases hd with hd|hd
  · exact ⟨a,by omega⟩
  · exact ⟨a+1,by omega⟩

theorem bottom {L x y : ℕ} (hl : 0<L) (hs : 2*y^2+1=2*x^2+3^L) : 9 ∣ x^2 := by
  have h3 : 3 ∣ 3^L := dvd_pow_self _ hl.ne'
  have sq (z : ℕ) : z^2%3=0 ∨ z^2%3=1 := by
    have := Nat.mod_lt z (by decide : 0 < 3)
    rw [Nat.pow_mod]
    interval_cases z % 3 <;> decide
  have h0 := sq x
  have h1 := sq y
  exact pow_dvd_pow_of_dvd
    (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero (by omega : x^2%3=0))) 2

theorem no_lift {L x y t : ℕ} {D p : ℤ} (ht : 0<t) (hl : 3*t+2≤L)
    (hs : 2*y^2+1=2*x^2+3^L) (hc : Clean (3*t+2) (x^2))
    (hd : Side t D) (hp : |p| < (3:ℤ)^t)
    (he : 9*((3:ℤ)^t)^3 ∣ D*y-p) : False := by
  obtain ⟨d,hd'⟩ := hd.even
  obtain ⟨Q,hq⟩ := he
  obtain ⟨Z,hz⟩ := bottom (by omega : 0<L) hs
  have hZ : Clean (3*t) Z := by
    have hh := hc.tail (s:=2) (k:=3*t) (by omega)
    rw [hz,show (3:ℕ)^2=9 by decide, Nat.mul_div_cancel_left Z (by decide : 0<9)] at hh
    exact hh
  have hu := three_le ht
  have hD : (3:ℤ)^t-1 ≤ D := by rcases hd with h|h <;> omega
  have hp' : p^2 ≤ D^2 := by
    have := sq_le_sq.mpr (show |p|≤|D| by rw [abs_of_pos (by omega : 0<D)]; omega)
    exact this
  have hL : ∃ a : ℤ, (3:ℤ)^L=9*((3:ℤ)^t)^3*a := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hl
    refine ⟨3^a,?_⟩
    rw [ha,pow_add,pow_add,mul_comm 3 t,pow_mul]
    ring
  obtain ⟨a,ha⟩ := hL
  rw [hz] at hs
  have hs' : 2*(y:ℤ)^2+1=2*(9*(Z:ℤ))+(3:ℤ)^L := by exact_mod_cast hs
  rw [ha] at hs'
  apply block_bound (K:=p^2+2*d^2) (q:=Q*(D*y+p)-2*d^2*a) ht hZ hd
  · have : 0<d := by omega
    positivity
  · rw [hd'] at hp' ⊢
    linarith
  · rw [hd'] at hq ⊢
    linear_combination -2*d^2*hs' + (2*d*y+p)*hq

/-- Once a short signed remainder occurs, any better rational approximation
with even multiplier coprime to 3 must have large determinant. -/
theorem determinant {L x y t : ℕ} {D E p q : ℤ} (ht : 0<t) (hl : 3*t+2≤L)
    (hs : 2*y^2+1=2*x^2+3^L) (hc : Clean (3*t+2) (x^2))
    (hn : Near y t D p) (he : 2 ∣ E) (he3 : ¬3 ∣ E)
    (hq : 9*((3:ℤ)^t)^3 ∣ E*y-q) :
    2*((3:ℤ)^t)^3 ≤ |D*q-E*p| := by
  obtain ⟨hd,hp,a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hq
  have hna : ¬9 ∣ a := by
    rintro ⟨u,hu⟩
    exact no_lift ht hl hs hc hd hp ⟨u,by rw [ha,hu];ring⟩
  have hne : E*a - 9*D*b ≠ 0 := by
    intro h
    have hdiv : 9 ∣ E*a := ⟨D*b,by linarith⟩
    have hm := Int.emod_eq_zero_of_dvd hdiv
    rw [Int.mul_emod] at hm
    have hr := Int.emod_nonneg E (by decide : (9:ℤ)≠0)
    have hu := Int.emod_lt_of_pos E (by decide : (0:ℤ)<9)
    have hr3 : E%9 ≠ 0 ∧ E%9 ≠ 3 ∧ E%9 ≠ 6 := by omega
    interval_cases E%9 <;> omega
  have hev : 2 ∣ E*a - 9*D*b :=
    dvd_sub (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd.even _) _)
  have hlow : 2 ≤ |E*a - 9*D*b| := by rw [abs_eq_max_neg]; omega
  have heq : D*q-E*p=((3:ℤ)^t)^3*(E*a-9*D*b) := by
    linear_combination E*ha - D*hb
  rw [heq,abs_mul,abs_of_pos (by positivity : 0 < ((3:ℤ)^t)^3),mul_comm 2]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

theorem separated {L x y t u : ℕ} {D E p q : ℤ} (ht : 0<t) (htu : t<u)
    (hl : 3*t+2≤L) (hs : 2*y^2+1=2*x^2+3^L) (hc : Clean (3*t+2) (x^2))
    (hn : Near y t D p) (hm : Near y u E q) : 2*t < u := by
  by_contra! hu
  have hd := hn.1
  have he := hm.1
  have hE : ¬3 ∣ E := by
    have : (3:ℤ) ∣ 3^u := dvd_pow_self _ (by omega)
    rcases he with h|h <;> omega
  have hdv : 9*((3:ℤ)^t)^3 ∣ E*y-q := by
    apply dvd_trans _ hm.2.2
    rw [← pow_mul,← pow_mul,show (9:ℤ)=3^2 by norm_num, ← pow_add]
    exact pow_dvd_pow _ (by omega)
  have hdet := determinant ht hl hs hc hn he.even hE hdv
  have hbound := abs_sub (D*q) (E*p)
  rw [abs_mul, abs_mul] at hbound
  have ht3 := three_le ht
  have hu3 := three_le (show 0<u by omega)
  have hD : |D| ≤ (3:ℤ)^t+1 := by rw [abs_le]; rcases hd with h|h <;> omega
  have hE' : |E| ≤ (3:ℤ)^u+1 := by rw [abs_le];rcases he with h|h <;> omega
  have hp : |p| ≤ (3:ℤ)^t-1 := by have := hn.2.1; omega
  have hq : |q| ≤ (3:ℤ)^u-1 := by have := hm.2.1; omega
  have htu' : (3:ℤ)^u ≤ ((3:ℤ)^t)^2 := by
    rw [← pow_mul,mul_comm t 2]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hu
  linarith only [hdet,hbound,
    mul_le_mul hD hq (abs_nonneg _) (by omega),
    mul_le_mul hE' hp (abs_nonneg _) (by omega),
    mul_le_mul_of_nonneg_left htu' (by positivity : 0≤(3:ℤ)^t)]

end TernaryGap
