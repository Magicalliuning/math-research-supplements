import Normalize
import SevenTree

namespace HalfRuns
namespace Mixed

theorem seven_carry {T A R B l m : ℤ} (h : Range T A R)
    (hb : 0≤B) (hb1 : 2*B<T) (he : A+m*R-B=T*l) (hm : m=7 ∨ m= -7) :
    l=4 ∨ l=5 ∨ l= -4 := by
  obtain ⟨ha,hb2⟩ := h.lines
  have ht := h.large
  have hlo := h.bot
  have hhi := h.top
  have ht0 : 0≤T := by omega
  rcases hm with rfl|rfl
  · have h1 : 4 ≤ l := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left (show l≤3 by omega) ht0
      omega
    have h2 : l≤5 := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left (show 6≤l by omega) ht0
      omega
    omega
  · have h1 : -4 ≤ l := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left (show l≤ -5 by omega) ht0
      omega
    have h2 : l≤ -4 := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left (show -3≤l by omega) ht0
      omega
    omega

theorem seven_forbidden {n x y B C : ℕ} {m l : ℤ} (hn : 5≤n)
    (hs : SFAWindow n x y) (h : Legal n (x^2) (x*y) m B C l) (hm : m=7 ∨ m= -7) :
    False := by
  have h2 := h.second
  push_cast at h2
  have hm2 : m^2=((49:ℕ):ℤ) := by rcases hm with rfl|rfl <;> decide
  have hlo := seven_carry (window_range hn hs) (show 0≤(B:ℤ) by omega)
    (by exact_mod_cast h.bsmall) h2 hm
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℕ,(c:ℤ)=m^2-8*l ∧ (c=9 ∨ c=81) := by
    rcases hlo with h4|h5|h4'
    · have ht := h.third.of_dvd (dvd_pow_self (3:ℤ) (by omega : n≠0))
      rw [hm2,h4] at ht
      change (8*(C:ℤ)+49)%3=(4*(49-1)*(↑(x^2):ℤ)+12*B+8*4)%3 at ht
      have hh := h.hC 1 (by omega)
      rw [pow_one] at hh
      omega
    · exact ⟨9,by omega,.inl rfl⟩
    · exact ⟨81,by omega,.inr rfl⟩
  obtain ⟨v,r,u,b,d,a,s,hv,hr,hu,hb,hd,h3,he,hsmall,hend,ha,he'⟩ :=
    normalized hn hs h (by decide : 1≤49) hm2 hc
  exact Tree.seven_impossible hv hr hu hb hd h3 he hsmall hend ha hc' he'

/-- Excludes all first and second Taylor coefficients of odd cyclotomic
splits with at most three distinct odd primes in the multiplicity.
Only the displayed one-factor residue is a hypothesis in this theorem. -/
theorem first_eight {n L x y z w : ℕ} {a : ℤ} (hn : 5≤n) (hs : SFAWindow n x y)
    (hl : 3*n≤L) (hw : SFAWindow L z w) (hlow : -3≤a) (hhigh : a≤4)
    (ha : ((w:ℤ)-z)^2 ≡ ((y:ℤ)-x)^2*weight a (3^n) [ZMOD 3^(3*n)]) :
    SFAFirst L (z^2) := by
  by_cases hm : 1-2*a=7 ∨ 1-2*a= -7
  · apply window_first hw
    intro hlegal
    obtain ⟨B,C,l,h⟩ := from_windows hs hl hw ha hlegal
    exact seven_forbidden hn hs h hm
  exact first_six hn hs hl hw (by omega) (by omega) ha

end Mixed
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Mixed.seven_carry
#print axioms HalfRuns.Mixed.seven_forbidden
#print axioms HalfRuns.Mixed.first_eight
