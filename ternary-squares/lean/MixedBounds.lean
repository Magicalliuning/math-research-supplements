import MixedExpansion

namespace HalfRuns
namespace Mixed

/-- A is the low square, R the product of the two short roots. -/
structure Range (T A R : ℤ) : Prop where
  large : 243≤T
  bot : T≤3*A
  top : 2*A<T
  pos : 0≤R
  sq : 2*R^2=A*(2*A+T-1)

theorem window_range {n x y : ℕ} (hn : 5≤n) (hs : SFAWindow n x y) :
    Range (3^n) (x^2) ((x:ℤ)*y) := by
  have hb := Nat.pow_le_pow_right (by decide : (0:ℕ)<3) hn
  have h1 : 2*(y:ℤ)^2+1=2*(x:ℤ)^2+3^n := by exact_mod_cast hs.1
  refine ⟨by exact_mod_cast hb,by exact_mod_cast hs.2.2,by exact_mod_cast hs.2.1,
    by positivity,?_⟩
  linear_combination (x:ℤ)^2*h1

theorem Range.lines {T A R : ℤ} (h : Range T A R) :
    6*A+T < 6*R ∧ 14*R < 14*A+3*T := by
  obtain ⟨ht,hb,ha,hr,hs⟩ := h
  have ht0 : 0 < T := by omega
  have h1 := mul_le_mul_of_nonneg_left hb ht0.le
  have h2 := mul_le_mul_of_nonneg_left ha.le ht0.le
  have ht1 := mul_le_mul_of_nonneg_left ht ht0.le
  have ht2 : 0<T^2 := by positivity
  constructor
  · by_contra! he
    have := pow_le_pow_left₀ (by omega : 0≤6*R) he 2
    linarith only [this,h1,ha,hs,ht1,ht0]
  · by_contra! he
    have := pow_le_pow_left₀ (by omega : 0≤14*A+3*T) he 2
    linarith only [this,hs,h2,ht2,hb,ht0]

theorem Range.at_edge {T A R : ℤ} (h : Range T A R) (he : T=3*A) :
    15*R<8*T := by
  obtain ⟨ht,_,_,_,hs⟩ := h
  subst T
  by_contra! hh
  have := pow_le_pow_left₀ (by omega : 0 ≤ 8*(3*A)) hh 2
  linarith only [this,hs,ht,sq_nonneg A]

theorem valuation_three (x : ℕ) (hx : 0<x) :
    ∃ v u : ℕ, x=3^v*u ∧ ¬ 3 ∣ u := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hd : 3 ∣ x
    · obtain ⟨z,hz⟩ := hd
      obtain ⟨v,u,he,hu⟩ := ih z (by omega) (by omega)
      exact ⟨v+1,u,by rw [hz,he,pow_succ]; ring,hu⟩
    · exact ⟨0,x,by simp,hd⟩

theorem valuation_interior {n x y : ℕ} (hn : 5≤n) (hs : SFAWindow n x y)
    (hgt : 3^n<3*x^2) :
    ∃ v u : ℕ, 1≤v ∧ 2*v+2≤n ∧ ¬ 3 ∣ u ∧ x^2=(3^v)^2*u := by
  have hx : 0<x := by
    by_contra! he
    rw [show x=0 by omega] at hgt
    simp at hgt
  obtain ⟨v,u,hxv,hu⟩ := valuation_three x hx
  have h3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow
    (show 3 ∣ x^2 by have := window_bottom (by omega) hs; omega)
  have hv : 1≤v := by
    by_contra! hh
    rw [show v=0 by omega,pow_zero,one_mul] at hxv
    exact hu (hxv ▸ h3)
  have hs1 : x^2=(3^v)^2*u^2 := by rw [hxv,mul_pow]
  have htop := hs.2.1
  have hsize : 2*v+2 ≤ n := by
    by_contra! ha
    have hd : 3^n ∣ 3*x^2 := by
      rw [hs1,← pow_mul,← mul_assoc,← pow_succ']
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    obtain ⟨k,hk⟩ := hd
    have hk2 : 2 ≤ k := by
      by_contra! hh
      have h := Nat.mul_le_mul_left (3^n) (by omega : k≤1)
      omega
    have h := Nat.mul_le_mul_left (3^n) hk2
    omega
  exact ⟨v,u^2,hv,hsize,fun hd => hu (Nat.prime_three.dvd_of_dvd_pow hd),hs1⟩

theorem short_factors {n x y : ℕ} (hn : 5≤n) (hs : SFAWindow n x y) :
    3^n=2*(y-x)*(y+x)+1 ∧ 4≤y-x ∧ 4*(y-x)<y+x ∧ y+x≤6*(y-x) ∧ y+x=(y-x)+2*x := by
  have ht : 243 ≤ (3:ℕ)^n := Nat.pow_le_pow_right (by decide : (0:ℕ)<3) hn
  obtain ⟨he,ha,hb⟩ := hs
  have hxy : x ≤ y := le_of_not_gt (fun hh => by
    have := Nat.pow_le_pow_left hh.le 2
    omega)
  let D := y-x
  let E := y+x
  have hd : D+x=y := by dsimp [D]; omega
  have he' : E=D+2*x := by dsimp [E]; omega
  have hp : 3^n=2*D*E+1 := by
    rw [← hd] at he
    rw [he']
    nlinarith only [he]
  have hsx : E^2+D^2=4*x^2+2*D*E := by rw [he']; ring
  have h1 : 4*D<E := by
    by_contra! hle
    have h2 := Nat.mul_le_mul_left D hle
    have hz := Nat.mul_le_mul_left (E-D) hle
    rw [Nat.sub_mul E D E,Nat.sub_mul E D (4*D)] at hz
    have h5 := Nat.mul_le_mul_right E (show D≤E by omega)
    have h6 := Nat.mul_le_mul_right (4*D) (show D≤E by omega)
    have h7 : E*E+D*(4*D) ≤ E*(4*D)+D*E := by omega
    nlinarith only [hp,hsx,hb,h2,h7]
  have h2 : E≤6*D := by
    by_contra! hle
    have h3 := Nat.mul_le_mul_left E (show 6*D+1 ≤ E by omega)
    have h4 : 2 ≤ E := by
      by_contra! hh
      have h5 := Nat.mul_le_mul (by omega : D≤1) (by omega : E≤1)
      nlinarith only [hp,h5,ht]
    nlinarith only [hp,hsx,ha,h3,h4]
  have h3 : 4≤D := by
    by_contra! hle
    have h4 := Nat.mul_le_mul (by omega : D≤3) (by omega : E≤18)
    nlinarith only [hp,ht,h4]
  exact ⟨hp,h3,h1,h2,he'⟩

end Mixed
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Mixed.window_range
#print axioms HalfRuns.Mixed.Range.lines
#print axioms HalfRuns.Mixed.Range.at_edge
#print axioms HalfRuns.Mixed.valuation_three
#print axioms HalfRuns.Mixed.valuation_interior
#print axioms HalfRuns.Mixed.short_factors
