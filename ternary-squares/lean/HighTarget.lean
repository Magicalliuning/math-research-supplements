import HighBand

namespace HalfRuns
namespace Tune

theorem square_grid {u H x B q : ℕ} (hh : 0<H)
    (hl : 1000000*B*q<u^2) (hr : (u+5)^2<1000000*(B+1)*q)
    (h1 : u*H<1000*q*x) (h2 : 1000*q*x<(u+5)*H) :
    B*H^2<q*x^2 ∧ q*x^2<(B+1)*H^2 := by
  have h3 := Nat.mul_lt_mul_of_pos_right hl (show 0<H^2 by positivity)
  have h4 := Nat.mul_lt_mul_of_pos_right hr (show 0<H^2 by positivity)
  have h5 := Nat.pow_le_pow_left h1.le 2
  have h6 := Nat.pow_le_pow_left h2.le 2
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=1000000*q)
    nlinarith only [h3,h5]
  · apply Nat.lt_of_mul_lt_mul_left (a:=1000000*q)
    nlinarith only [h4,h6]

theorem height_lower (r s : ℕ) : r<height r s := by
  have hr : r<5^r := Nat.lt_pow_self (by decide)
  have h1 : 5^r≤10*5^r := Nat.le_mul_of_pos_left _ (by decide)
  exact hr.trans_le (h1.trans (Nat.le_mul_of_pos_right _ (by positivity : 0<11^s)))

/-- A two-ended theorem for the actual even full-order equations.
The length may depend on both targets. Arbitrarily large lower bounds are allowed. -/
theorem two_ends {z B q : ℕ} (hz : 3 ∣ z) (hn : ¬9 ∣ z)
    (hi : Interior B q) (k N : ℕ) :
    ∃ h A J x y : ℕ, N≤h ∧ k≤h ∧ Realized h A J x y ∧
      x ≡ z [MOD 3^k] ∧ B*(3^h)^2<q*x^2 ∧ q*x^2<(B+1)*(3^h)^2 := by
  have hq := hi.pos
  obtain ⟨u,hlo,hhi,hleft,hright⟩ := hi.grid
  obtain ⟨a,ha,hb,hsl,hsr⟩ := grid_bracket hq hlo hhi
  obtain ⟨r,s,hr,ht,h1,h2⟩ := tune hz (show 0<a by omega) (by omega : a<a+1)
    (by omega : 0<1000*q) (k+1) (N+k+1000*q+2)
  have hh := height_lower r s
  have hbnd := grid_band ha hb h1 h2
  obtain ⟨x,y,hw,hx⟩ := realize (by omega : k+1+1≤height r s) (by omega) hz hn ht hbnd
  have hs := to_slice (by positivity : 0<11^(s+2)) (by omega : a+1≤2*(1000*q))
    (by omega : u+2≤1000*q) h1 h2 hsl hsr
  have hH : height r s<3^(height r s) := Nat.lt_pow_self (by decide)
  obtain ⟨hl,hu⟩ := hs.close hbnd (by omega : 1000*q≤3^(height r s))
    (by positivity) hw.formula
  exact ⟨height r s,5^(r+2),11^(s+2),x,y,by omega,by omega,hw,
    hx.of_dvd (pow_dvd_pow 3 (by omega : k≤k+1+1)),
    square_grid (by positivity) hleft hright hl hu⟩

theorem high_part {h m x B : ℕ} (hm : m≤2*h)
    (hl : B*(3^h)^2<3^m*x^2) (hu : 3^m*x^2<(B+1)*(3^h)^2) :
    x^2/3^(2*h-m)=B := by
  have he : (3^h)^2=3^m*3^(2*h-m) := by
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le hm,mul_comm h]
  rw [he] at hl hu
  have hp : 0<3^(2*h-m) := by positivity
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply Nat.lt_of_mul_lt_mul_left (a:=3^m)
    nlinarith only [hu]
  · apply (Nat.le_div_iff_mul_le hp).mpr
    apply le_of_lt
    apply Nat.lt_of_mul_lt_mul_left (a:=3^m)
    nlinarith only [hl]

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.square_grid
#print axioms HalfRuns.Tune.height_lower
#print axioms HalfRuns.Tune.two_ends
#print axioms HalfRuns.Tune.high_part
