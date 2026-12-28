import MixedBounds

namespace HalfRuns
namespace Mixed

theorem five_carry {T A R B l m : ℤ} (h : Range T A R)
    (hb : 0≤B) (hb1 : 2*B<T) (he : A+m*R-B=T*l) (hm : m=5 ∨ m= -5) :
    T<3*A ∧ ((m=5 ∧ (l=3 ∨ l=4)) ∨ (m= -5 ∧ l= -3)) := by
  obtain ⟨ha,hb2⟩ := h.lines
  have ht := h.large
  have hlo := h.bot
  have hhi := h.top
  have ht0 : 0≤T := by omega
  have hl : (m=5 ∧ (l=3 ∨ l=4)) ∨ (m= -5 ∧ l= -3) := by
    rcases hm with rfl|rfl
    · have h1 : 3 ≤ l := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_left (show l≤2 by omega) ht0
        omega
      have h2 : l≤4 := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_left (show 5≤l by omega) ht0
        omega
      exact .inl ⟨rfl,by omega⟩
    · have h1 : -3 ≤ l := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_left (show l≤ -4 by omega) ht0
        omega
      have h2 : l≤ -3 := by
        by_contra! hn
        have := mul_le_mul_of_nonneg_left (show -2≤l by omega) ht0
        omega
      exact .inr ⟨rfl,by omega⟩
  refine ⟨?_,hl⟩
  by_contra! hh
  have hh1 := h.at_edge (by omega)
  rcases hl with ⟨rfl,h|h⟩|⟨rfl,h⟩ <;> rw [h] at he <;> omega

theorem five_mod {T A R B l m : ℤ} (hs : 2*R^2=A*(2*A+T-1))
    (he : A+m*R-B=T*l) (hm : m^2=25) :
    2*B^2+25*A ≡ 4*A*B+48*A^2 [ZMOD T] := by
  have hb : B-A=m*R-T*l := by omega
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-25*A+4*m*R*l-2*T*l^2,?_⟩
  linear_combination -25*hs - 2*R^2*hm - 2*((B-A)+(m*R-T*l))*hb

theorem four_bad {n A B C : ℕ} (hn : 5≤n) (hc : MirrorDigits n C)
    (he : 8*(C:ℤ)+25 ≡ 96*(A:ℤ)+12*B+32 [ZMOD 3^n]) : False := by
  have h1 := he.of_dvd (dvd_pow_self (3:ℤ) (by omega : n≠0))
  change (8*(C:ℤ)+25)%3=(96*(A:ℤ)+12*B+32)%3 at h1
  have h2 := hc 1 (by omega)
  rw [pow_one] at h2
  omega

theorem five_forbidden {n x y B C : ℕ} {m l : ℤ} (hn : 5≤n)
    (hs : SFAWindow n x y) (h : Legal n (x^2) (x*y) m B C l) (hm : m=5 ∨ m= -5) :
    False := by
  have hr := window_range hn hs
  have hx := h.second
  have ht := h.third
  push_cast at hx ht
  have hmc := five_carry hr (show 0 ≤ (B:ℤ) by omega) (by exact_mod_cast h.bsmall) hx hm
  obtain ⟨v,u,hv,hvn,hu,hu'⟩ := valuation_interior hn hs (by exact_mod_cast hmc.1)
  have h25 : m^2=25 := by rcases hm with rfl|rfl <;> decide
  have h1 := five_mod hr.sq hx h25
  have h2 : 2*B^2+25*x^2 ≡ 4*x^2*B+48*(x^2)^2 [MOD 3^n] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    exact Int.modEq_iff_dvd.mp h1
  rw [h25,show (4:ℤ)*(25-1)=96 by decide] at ht
  have hc : l=3 ∨ l= -3 := by
    have hc0 := h.hC
    rcases hmc.2 with ⟨_,h|h⟩|⟨_,h⟩
    · exact .inl h
    · rw [h,show (8:ℤ)*4=32 by decide] at ht
      exact (four_bad (A:=x^2) (B:=B) hn hc0 (by push_cast; exact ht)).elim
    · exact .inr h
  obtain ⟨d,hd,he⟩ : ∃ d : ℕ, d≤12 ∧ (d:ℤ)+l=3 := by
    rcases hc with h|h
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨6,by decide,by omega⟩
  have h4 : 8*(C+d)+1 ≡ 12*B+96*(x^2) [MOD 3^n] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    rw [show 12*(B:ℤ)+96*(x:ℤ)^2-(8*((C:ℤ)+d)+1) =
       96*(x:ℤ)^2+12*B+8*l-(8*C+25) by linear_combination -8*he]
    exact ht.dvd
  have h5 := h.hA
  rw [hu'] at h2 h4 h5
  exact Coupled.shifted hv hn hvn hu hd h5 h.hB h.hC ⟨h2,h4⟩

end Mixed
namespace Mixed

theorem small_forbidden {n x y B C : ℕ} {m l : ℤ} (hn : 5≤n)
    (hs : SFAWindow n x y) (h : Legal n (x^2) (x*y) m B C l)
    (hm : m= -1 ∨ m=1 ∨ m=3) : False := by
  have hr := window_range hn hs
  have hx := h.second
  have ht := h.third
  push_cast at hx ht
  obtain ⟨ha,hb⟩ := hr.lines
  have hlo := hr.bot
  have hhi := hr.top
  have ht0 := hr.large
  have h0 : 0 ≤ (3:ℤ)^n := by positivity
  have hB : 2*(B:ℤ)<3^n := by exact_mod_cast h.bsmall
  have hD := h.hC 1 (by omega)
  rw [pow_one] at hD
  have hc := ht.of_dvd (dvd_pow_self (3:ℤ) (by omega : n≠0))
  change (8*(C:ℤ)+m^2)%3=(4*(m^2-1)*(x:ℤ)^2+12*B+8*l)%3 at hc
  rcases hm with rfl|rfl|rfl
  · rcases le_or_gt l (-1) with h1|h1
    · have := mul_le_mul_of_nonneg_left h1 h0
      omega
    · have := mul_le_mul_of_nonneg_left (show 0≤l by omega) h0
      omega
  · have h1 : l=1 := by
      rcases lt_trichotomy l 1 with h1|h1|h1
      · have := mul_le_mul_of_nonneg_left (show l≤0 by omega) h0
        omega
      · exact h1
      · have := mul_le_mul_of_nonneg_left (show 2≤l by omega) h0
        omega
    norm_num at hc
    omega
  · have h1 : l=2 := by
      rcases lt_trichotomy l 2 with h1|h1|h1
      · have := mul_le_mul_of_nonneg_left (show l≤1 by omega) h0
        omega
      · exact h1
      · have := mul_le_mul_of_nonneg_left (show 3≤l by omega) h0
        omega
    have h9 : (9:ℤ) ∣ (x:ℤ)^2 := by exact_mod_cast window_bottom (by omega) hs
    norm_num at hc
    omega

/-- All six adjacent allowable coefficients are impossible. The factor
congruence alone is used. No divisibility between n and L is required. -/
theorem first_six {n L x y z w : ℕ} {a : ℤ} (hn : 5≤n) (hs : SFAWindow n x y)
    (hl : 3*n≤L) (hw : SFAWindow L z w) (hlow : -2≤a) (hhigh : a≤3)
    (ha : ((w:ℤ)-z)^2 ≡ ((y:ℤ)-x)^2*weight a (3^n) [ZMOD 3^(3*n)]) :
    SFAFirst L (z^2) := by
  by_cases he : a=2
  · subst a
    obtain ⟨hp,hd,hE,hF,hxy⟩ := short_factors hn hs
    have he' : 2*(w:ℤ)^2+1=2*(z:ℤ)^2+3^L := by exact_mod_cast hw.1
    have hmod : 2*((w:ℤ)-z)*(w+z) ≡ -1 [ZMOD 3^(3*n)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show -1-2*((w:ℤ)-z)*(w+z)=-(3^L) by linear_combination -he']
      exact dvd_neg.mpr (pow_dvd_pow 3 hl)
    rw [mul_comm 3 n,pow_mul] at hmod ha
    have hh := other_factor (x:=(x:ℤ)) (y:=(y:ℤ)) (by exact_mod_cast hs.1) hmod ha
    have hr : weight (1-2) ((3:ℤ)^n)=(1-3^n)^2 := by unfold weight; ring
    rw [hr,← pow_mul,mul_comm n 3] at hh
    exact (window_embedded (by omega) hp hd hE hF ⟨x,hxy⟩ hl hw
      (by push_cast; exact hh)).1
  apply window_first hw
  intro hm
  obtain ⟨B,C,l,h⟩ := from_windows hs hl hw ha hm
  by_cases hu : 1-2*a=5 ∨ 1-2*a= -5
  · exact five_forbidden hn hs h hu
  · exact small_forbidden hn hs h (by omega)

end Mixed
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Mixed.five_carry
#print axioms HalfRuns.Mixed.five_mod
#print axioms HalfRuns.Mixed.four_bad
#print axioms HalfRuns.Mixed.five_forbidden
#print axioms HalfRuns.Mixed.small_forbidden
#print axioms HalfRuns.Mixed.first_six
