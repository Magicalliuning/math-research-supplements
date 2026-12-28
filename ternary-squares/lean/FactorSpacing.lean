import FactorBounds

namespace HalfRuns
namespace Factor

/-- Compare two factorizations of the same repunit. -/
theorem difference {U V x y z w D : ℕ} (hu : 0<U) (hd : 0<D)
    (h1 : y=x+U) (h2 : w=z+V) (he : V=U+D)
    (ha : 2*U^2+1+4*U*x=2*V^2+1+4*V*z) :
    w<y ∧ 2*U*(y-w)=D*(D+2*z) ∧ 2*V*(y-w)+D^2=2*D*x := by
  subst V
  have hb : 2*U*y=2*U*w+D*(D+2*z) := by
    rw [h1,h2]
    nlinarith only [ha]
  have hpos : 0<D*(D+2*z) := by positivity
  have hw : w<y := lt_of_mul_lt_mul_left (by omega : 2*U*w<2*U*y) (by omega)
  have hc : 2*(U+D)*y+D^2=2*(U+D)*w+2*D*x := by
    rw [h1,h2]
    nlinarith only [ha]
  have hw2 := Nat.mul_le_mul_left (2*(U+D)) hw.le
  rw [Nat.mul_sub,Nat.mul_sub]
  exact ⟨hw,by omega,by omega⟩

theorem diff_ratio {U V x z D b : ℕ} (hu : 0<U) (hd : 0<D) (he : V=U+D)
    (hx : 2*x<5*U) (hz : 5*V<3*z)
    (h1 : 2*U*b=D*(D+2*z)) (h2 : 2*V*b+D^2=2*D*x) :
    2*b<5*D ∧ 5*D<3*b := by
  have h3 := Nat.mul_lt_mul_of_pos_left hx hd
  have h4 := Nat.mul_lt_mul_of_pos_left hz hd
  constructor
  · apply lt_of_mul_lt_mul_left _ (by omega : 0≤V)
    nlinarith only [h2,h3,Nat.mul_le_mul_left D (show U≤V by omega),Nat.zero_le (D^2)]
  · apply lt_of_mul_lt_mul_left _ hu.le
    nlinarith only [h1,h4,Nat.mul_le_mul_left D (show U≤V by omega),Nat.zero_le (D^2)]

theorem extract_steps {m U V b z : ℕ}
    (hu : ¬ 3 ∣ U) (h3 : 3 ∣ z) (hm : 0<m)
    (h : U%3^m=V%3^m) (hp : U%2=V%2) (hlt : U<V)
    (hb : 2*U*b=(V-U)*((V-U)+2*z)) :
    ∃ d e : ℕ, V-U=3^m*d ∧ b=3^m*e ∧ d%2=0 ∧ 3 ∣ e ∧
      2*U*e=d*(3^m*d+2*z) := by
  let M := 3^m
  have hc : Nat.Coprime 3 (2*U) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun he => (Nat.prime_three.dvd_mul.mp he).elim (by decide) hu)
  have hd : M ∣ V-U := by
    have he : U ≡ V [MOD M] := h
    exact (Nat.modEq_iff_dvd' hlt.le).mp he
  obtain ⟨d,hD⟩ := hd
  rw [hD] at hb
  have he : M ∣ b := (hc.pow_left m).dvd_of_dvd_mul_left
    (show M ∣ 2*U*b by rw [hb,mul_assoc]; exact dvd_mul_right M _)
  obtain ⟨e,hE⟩ := he
  have ht : 2*U*e=d*(M*d+2*z) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<M by dsimp [M]; positivity)
    rw [hE] at hb
    linear_combination hb
  have hM : M%2=1 := by
    dsimp [M]
    rw [Nat.pow_mod]
    norm_num
  have h2 : d%2=0 := by
    have ha : M*d%2=0 := by omega
    rwa [Nat.mul_mod,hM,one_mul,Nat.mod_mod] at ha
  have hM3 : 3 ∣ M := dvd_pow_self 3 hm.ne'
  have h5 : 3 ∣ M*d+2*z := dvd_add (dvd_mul_of_dvd_left hM3 _) (dvd_mul_of_dvd_right h3 _)
  have h6 : 3 ∣ e := hc.dvd_of_dvd_mul_left
    (show 3 ∣ 2*U*e by rw [ht]; exact dvd_mul_of_dvd_right h5 _)
  exact ⟨d,e,hD,hE,h2,h6,ht⟩

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.difference
#print axioms HalfRuns.Factor.diff_ratio
#print axioms HalfRuns.Factor.extract_steps
