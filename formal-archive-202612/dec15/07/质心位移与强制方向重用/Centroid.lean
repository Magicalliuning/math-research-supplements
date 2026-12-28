import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

namespace Centroid

theorem translation {K : Type*} [CommRing K] (x z g fX fY fZ : K) :
    (fY-fX)*(x-1)*(x+(1-2*g))+(1-x)*(2*(z-g)*(fY-fZ)) =
      (1-x)*((x+(1-2*g))*(fX-fY)+2*(z-g)*(fY-fZ)) := by ring

theorem shift {K : Type*} [CommRing K] (x z g b X Z G : K)
    (hx : b*X = b+x) (hz : b*Z = b+z) (hg : b*G = b+g)
    (u v : K) :
    (x+b)*u+2*(z-g)*v = b*(X*u+2*(Z-G)*v) := by
  calc
    _ = (b*X)*u+2*(b*Z-b*G)*v := by rw [hx,hz,hg];ring
    _ = _ := by ring

theorem lastWeight {K : Type*} [CommRing K] (α θ r : K) (h : ℕ)
    (ha : -2*α = 1) (hr : r^(h+1) = θ) (ht : θ^(h+1) = 1) :
    -2*(α*θ^h)*r^(h+1) = 1 := by
  calc
    _ = (-2*α)*(θ^h*θ) := by rw [hr];ring
    _ = _ := by rw [← pow_succ, ht, ha, mul_one]

theorem lastContradiction {K : Type*} [CommRing K] (l : K) (hn : (3:K) ≠ 0)
    (h : -2*l = 3-2*l) : False := by
  apply hn
  calc
    (3:K) = (3-2*l)-(-2*l) := by ring
    _ = 0 := by rw [h,sub_self]

theorem tangent {K : Type*} [Field K] (d l : K) (h : d*(2*l) = 3) :
    -(1-d)*(2*l) = 3-2*l := by
  calc
    _ = d*(2*l)-2*l := by ring
    _ = _ := by rw [h]

theorem shiftRatio {K : Type*} [Field K] (d : K) (h : d ≠ 0) :
    -(d*(1-d⁻¹)) = 1-d := by
  rw [mul_sub, mul_one, mul_inv_cancel₀ h]
  ring

theorem lastError (h ρ e : ℚ) (hp : 0 < h) (he : 0 < e)
    (hh : (h+1)*ρ = 1) : 2 < 1+h*ρ+ρ+h*e := by nlinarith


theorem projection {K : Type*} [CommRing K] (l g x u : K) :
    -3+2*l+(4-2*l)*g+(3-2*l)*(1-x)*(1-g)+2*u =
      2*u+g+(2*l-3)*x+(3-2*l)*x*g := by ring

theorem diagonal {K : Type*} [CommRing K] (g : K) :
    -3+2+(4-2)*g+(3-2)*(1-g)*(1-g) = g^2 := by ring

theorem directions (l u x : ℤ) (p : ℤ) (hp : 7 ≤ p)
    (hl : l = 1 ∨ l = -1) (hu : u = 0 ∨ u = 1) (hx : x = 0 ∨ x = 1)
    (hd : p ∣ (1+2*u+(2*l-3)*x)) : l = 1 ∧ u = 0 ∧ x = 1 := by
  have h : -p < 1+2*u+(2*l-3)*x ∧ 1+2*u+(2*l-3)*x < p := by
    rcases hl with rfl|rfl <;> rcases hx with rfl|rfl <;> omega
  have he : 1+2*u+(2*l-3)*x = 0 := by
    by_contra hn
    have h1 := Int.le_of_dvd (show 0 < |1+2*u+(2*l-3)*x| from abs_pos.mpr hn)
      (show p ∣ |1+2*u+(2*l-3)*x| by
        rcases le_total 0 (1+2*u+(2*l-3)*x) with h'|h'
        · rwa [abs_of_nonneg h']
        · rw [abs_of_nonpos h']
          obtain ⟨y,hy⟩ := hd
          exact ⟨-y, by rw [hy,mul_neg]⟩)
    exact (not_le.mpr (abs_lt.mpr h)) h1
  rcases hl with rfl|rfl <;> rcases hx with rfl|rfl <;> omega

theorem nearTerms {K : Type*} [CommRing K] (g v w d2 d3 : K)
    (hu : 2*d2 = -v^2+2*g*v^2) (hw : 3*d3 = w^3-3*v^2*w) :
    3*(g^2+2*(d2+d3)) =
    3*(g^2-v^2)+6*g*v^2+2*w^3-6*v^2*w := by
  calc
    _ = 3*g^2+3*(2*d2)+2*(3*d3) := by ring
    _ = _ := by rw [hu,hw];ring

theorem cubic {K : Type*} [CommRing K] (T c : K) :
    3*T^3+(T+c)^3-3*T^2*(T+c) = T^3+3*T*c^2+c^3 := by ring

theorem precisions (p δ σ : ℚ) (hp : 7 ≤ p) (hd : 0 < δ)
    (hs : (p-1)*σ = p*δ) :
    σ < 2*δ ∧ 2*σ < 3*δ ∧ 3*σ < 4*δ ∧ 4*δ ≤ (p-3)*δ ∧
    3*σ < (p-1)*σ-σ := by
  have h0 : 0 < σ := by
    by_contra! hh
    have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p-1 by linarith) hh
    nlinarith
  have h1 : 0 < σ-δ := by
    by_contra! hh
    have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p by linarith) hh
    linarith
  have h2 := mul_le_mul_of_nonneg_right hp h1.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end Centroid
#print axioms Centroid.translation
#print axioms Centroid.shift
#print axioms Centroid.lastWeight
#print axioms Centroid.lastContradiction
#print axioms Centroid.tangent
#print axioms Centroid.shiftRatio
#print axioms Centroid.lastError
#print axioms Centroid.projection
#print axioms Centroid.diagonal
#print axioms Centroid.directions
#print axioms Centroid.nearTerms
#print axioms Centroid.cubic
#print axioms Centroid.precisions
