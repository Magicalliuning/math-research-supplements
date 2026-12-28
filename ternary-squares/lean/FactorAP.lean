import FactorPath

namespace HalfRuns
namespace Factor

theorem trit_ap {a b c e : ℕ} (ha : a<3) (hb : b<3) (hc : c<3) (he : e<3)
    (h1 : a≠e) (h2 : b≠e) (h3 : c≠e) (h : a+c ≡ 2*b [MOD 3]) :
    a=b ∧ b=c := by
  change (a+c)%3=2*b%3 at h
  interval_cases e <;> interval_cases b <;> interval_cases a <;> omega

theorem ap_step {A B C R e : ℕ} (hr : 0<R) (he : e<3)
    (ha : A/R%3≠e) (hb : B/R%3≠e) (hc : C/R%3≠e)
    (h1 : A%R=B%R) (h2 : B%R=C%R) (h : A+C ≡ 2*B [MOD R*3]) :
    A%(R*3)=B%(R*3) ∧ B%(R*3)=C%(R*3) := by
  let a := A/R%3
  let b := B/R%3
  let c := C/R%3
  have low (X : ℕ) : X%(R*3) = X%R + R*(X/R%3) := by
    have hh := Nat.mod_add_div (X%(R*3)) R
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hh
    exact hh.symm
  have ha' : A%(R*3) ≡ A [MOD R*3] := Nat.mod_mod _ _
  have hb' : B%(R*3) ≡ B [MOD R*3] := Nat.mod_mod _ _
  have hc' : C%(R*3) ≡ C [MOD R*3] := Nat.mod_mod _ _
  have h4 := (ha'.add hc').trans (h.trans (hb'.mul_left 2).symm)
  rw [low A,low B,low C,h1,← h2] at h4
  change B%R+R*a+(B%R+R*c) ≡ 2*(B%R+R*b) [MOD R*3] at h4
  have h5 : a+c ≡ 2*b [MOD 3] := by
    rw [Nat.modEq_iff_dvd] at h4 ⊢
    push_cast at h4 ⊢
    rw [show 2*(((B:ℤ)%R)+(R:ℤ)*b)-((((B:ℤ)%R)+(R:ℤ)*a)+(((B:ℤ)%R)+(R:ℤ)*c)) =
      (R:ℤ)*(2*b-((a:ℤ)+c)) by ring] at h4
    exact (mul_dvd_mul_iff_left (by omega : (R:ℤ)≠0)).mp h4
  obtain ⟨h6,h7⟩ := trit_ap (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) he ha hb hc h5
  rw [low A,low B,low C,h1,h2,h6,h7]
  exact ⟨rfl,rfl⟩

/-- Fixed v, common tested precision m. Windows may have different lengths. -/
theorem no_factor_ap {v m A B C : ℕ} (ha : Path v m A) (hb : Path v m B)
    (hc : Path v m C) (he : A+C ≡ 2*B [MOD 3^m]) :
    A%3^m=B%3^m ∧ B%3^m=C%3^m := by
  have hi : ∀ i ≤ m, A%3^i=B%3^i ∧ B%3^i=C%3^i := by
    intro i him
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      have hA := ha.no_digit (s:=i) him
      have hB := hb.no_digit (s:=i) him
      have hC := hc.no_digit (s:=i) him
      unfold lowPart at hA hB hC
      rw [h1] at hA
      rw [← h2] at hC
      have hh := he.of_dvd (pow_dvd_pow 3 him)
      rw [pow_succ] at hh ⊢
      exact ap_step (by positivity) (excluded_lt _ _ _) hA hB hC h1 h2 hh
  exact hi m le_rfl

/-- One of the three windows has an internal forbidden trit whenever the
factor progression is nonconstant modulo the common tested power. -/
theorem ap_first {v m L N K x y z w p q u b d : ℕ} (hv : 1≤v) (hm : 0<m)
    (hl : v+m≤L) (hn : v+m≤N) (hk : v+m≤K)
    (h1 : SFAWindow L x y) (h2 : SFAWindow N z w) (h3 : SFAWindow K p q)
    (hx : x=3^v*u) (hz : z=3^v*b) (hp : p=3^v*d)
    (hu : ¬3 ∣ u) (hb : ¬3 ∣ b) (hd : ¬3 ∣ d)
    (he : (y-x)+(q-p) ≡ 2*(w-z) [MOD 3^m]) (hne : (y-x)%3^m≠(w-z)%3^m) :
    SFAFirst L (x^2) ∨ SFAFirst N (z^2) ∨ SFAFirst K (p^2) := by
  by_cases ha : MirrorDigits L (x^2)
  · by_cases hc : MirrorDigits N (z^2)
    · right; right
      apply window_first h3
      intro hj
      exact hne (no_factor_ap (window_path h1 hv hx hu ha hm hl)
        (window_path h2 hv hz hb hc hm hn) (window_path h3 hv hp hd hj hm hk) he).1
    · exact .inr (.inl (window_first h2 hc))
  · exact .inl (window_first h1 ha)

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.trit_ap
#print axioms HalfRuns.Factor.ap_step
#print axioms HalfRuns.Factor.no_factor_ap
#print axioms HalfRuns.Factor.ap_first
