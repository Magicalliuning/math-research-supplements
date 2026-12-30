import CrossCore

namespace HalfRuns
namespace Span
open Sharp Cross

/-- The offset in a legal pair with increment two is a ternary repunit. -/
theorem power_offset {t e A J C v : ℕ} (he : e≤t)
    (ha : 3^e ∣ A) (hj : MirrorDigits t J) (hc : MirrorDigits t C)
    (hv : J=A+v) (hh : C=A+(2*v+2)) :
    ∀ k : ℕ, k≤e → 2*v+1≤3^k → ∃ j : ℕ, j≤k ∧ 2*v+1=3^j := by
  intro k
  induction k with
  | zero => exact fun _ h => ⟨0,le_refl _,by omega⟩
  | succ k ih =>
    intro hk hi
    rcases eq_or_lt_of_le hi with h|h
    · exact ⟨k+1,le_refl _,h⟩
    have hm : 2*v+2<3^(k+1) := by
      have h2 : 3^(k+1)%2=1 := by rw [Nat.pow_mod];norm_num
      omega
    have h1 := hc (k+1) (by omega)
    have hd : 3^(k+1) ∣ A := (pow_dvd_pow 3 hk).trans ha
    rw [hh,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hm] at h1
    rw [pow_succ] at h1
    have hl : v<3^k := by omega
    have h2 := hj k (by omega)
    have hd' : 3^k ∣ A := (pow_dvd_pow 3 (by omega : k≤e)).trans ha
    rw [hv,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd',zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hl] at h2
    obtain ⟨j,h3,h4⟩ := ih (by omega) (by omega)
    exact ⟨j,by omega,h4⟩

structure Pattern (e A J C j d Z : ℕ) : Prop where
  pos : 1≤j
  which : (d=0 ∧ j<e) ∨ (d=1 ∧ j=e)
  low : 3^(j+1) ∣ Z
  first : A=Z+d*3^j
  middle : J=Z+3^j/2
  last : C=Z+1+(1-d)*3^j

theorem classify {t e A J C D : ℕ} (f : Face t e A J C D) (hh : A+C=2*J+2) :
    ∃ j d Z : ℕ, Pattern e A J C j d Z := by
  have ht := f.less
  have he := f.ord
  have ha := f.low
  have hp := f.size.2.2.2
  have hb := (f.to_branch hh).not_zero
  rcases f.step hh with ⟨hw,h1⟩|h1
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hw
    have he' : 3^e=3*3^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤e)]
    obtain ⟨j,hj,h2⟩ := power_offset ht.le ha f.mb f.mc hv (by omega)
      (e-1) (by omega) (by omega)
    have h3 : 1≤j := by by_contra! h;rw [show j=0 by omega] at h2;omega
    refine ⟨j,0,A,h3,Or.inl ⟨rfl,by omega⟩,
      (pow_dvd_pow 3 (by omega : j+1≤e)).trans ha,by simp,by omega,?_⟩
    simp only [Nat.sub_zero,one_mul]
    omega
  · have h2 : A%3^(e+1)=3^e := by
      have h3 := f.ma (e+1) ht
      have h4 := f.exactV
      have h5 : 3^e ∣ A%3^(e+1) := (Nat.dvd_mod_iff (pow_dvd_pow 3 (by omega : e≤e+1))).mpr ha
      obtain ⟨q,hq⟩ := h5
      have hp' : 0<3^e := by positivity
      have hq' : q≠0 := by intro hz;exact h4 (Nat.dvd_of_mod_eq_zero (by rw [hq,hz,mul_zero]))
      have hq1 : q=1 := by
        by_contra hn
        have hge := Nat.mul_le_mul_left (3^e) (show 2≤q by omega)
        rw [hq,pow_succ] at h3
        omega
      rw [hq,hq1,mul_one]
    have h3 := Nat.mod_add_div A (3^(e+1))
    rw [h2] at h3
    refine ⟨e,1,A-3^e,by omega,Or.inr ⟨rfl,rfl⟩,⟨A/3^(e+1),by omega⟩,?_,?_,?_⟩
    · rw [one_mul];omega
    · omega
    · simp only [Nat.sub_self,zero_mul];omega

end Span
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Span.power_offset
#print axioms HalfRuns.Span.classify
