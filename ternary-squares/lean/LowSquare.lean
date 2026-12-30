import TuneStep

namespace HalfRuns
namespace Tune

theorem unit_sqrt {W : ℕ} (hw : W%3=1) (n : ℕ) :
    ∃ u : ℕ, u%3=1 ∧ u^2 ≡ W [MOD 3^(n+1)] := by
  induction n with
  | zero =>
    refine ⟨1,by decide,?_⟩
    change 1%3=W%3
    omega
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    let q := 3^(n+1)
    obtain ⟨d,hd⟩ := choose_offset he
    have hq : 3 ∣ q := dvd_pow_self 3 (by omega)
    have hs : 4*u^2 ≡ 1 [MOD 3] := by
      change 4*u^2%3=1%3
      rw [Nat.mul_mod,Nat.pow_mod,hu]
    refine ⟨u+q*(2*u*d),?_,?_⟩
    · have h : 3 ∣ q*(2*u*d) := dvd_mul_of_dvd_left hq _
      omega
    rw [pow_succ' 3 (n+1)]
    apply Nat.ModEq.trans _ hd
    change (u+q*(2*u*d))^2 ≡ u^2+q*d [MOD 3*q]
    rw [Nat.modEq_iff_dvd] at hs ⊢
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb⟩ := hq
    refine ⟨a*d-b*(2*(u:ℤ)*d)^2,?_⟩
    rw [hb]
    push_cast at ha ⊢
    linear_combination 3*(b:ℤ)*d*ha

/-- Any low square word with bottom trits 100 (usual printed order)
admits a short-tail square root at every requested precision. -/
theorem low_sqrt {Z : ℕ} (h : Z%27=9) (k : ℕ) :
    ∃ z : ℕ, 3 ∣ z ∧ ¬9 ∣ z ∧ z^2 ≡ Z [MOD 3^k] := by
  obtain ⟨u,hu,he⟩ := unit_sqrt (by omega : Z/9%3=1) k
  refine ⟨3*u,by omega,by omega,?_⟩
  have hh := he.of_dvd (pow_dvd_pow 3 (by omega : k≤k+1))
  rw [mul_pow]
  have hZ : 9*(Z/9)=Z := by omega
  simpa only [show (3:ℕ)^2=9 by decide,hZ] using hh.mul_left 9

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.unit_sqrt
#print axioms HalfRuns.Tune.low_sqrt
