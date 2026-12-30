import TernaryWindow

namespace HalfRuns
/-!
One-digit legality from a lowPart of the factor U = y-x. No shorter window,
order, gcd, or root-pair coincidence is assumed.
-/
namespace Factor

def mult (p : ℕ) : ℕ := 16*p^2
def numer (p : ℕ) : ℕ := 2*p^2+1
def base (p M : ℕ) : ℕ := (mult p)^(M-1)*(numer p)^2
def slope (p q : ℕ) : ℕ := 2*p*(numer p/q)%3
def digit (p q M d : ℕ) : ℕ := (base p M/M + slope p q*d)%3
def lowPart (U s : ℕ) : ℕ := U%3^s
def read (U v s : ℕ) : ℕ :=
  digit (lowPart U s) (3^v) (3^(v+s)) (U/3^s%3)

theorem cube_raise {a : ℤ} {i : ℕ} (ha : a ≡ 1 [ZMOD 3^(i+1)]) :
    a^3 ≡ 1 [ZMOD 3^(i+2)] := by
  obtain ⟨d,hd⟩ := ha.dvd
  rw [pow_succ] at hd
  have h : a=1-3^(i:ℕ)*3*d := by omega
  rw [h,show i+2=i+1+1 by omega,pow_succ,pow_succ]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨d-3*(3:ℤ)^i*d^2+3*((3:ℤ)^i)^2*d^3,?_⟩
  ring

theorem inverse_lift {a : ℕ} (ha : a%3=1) (i : ℕ) :
    a^(3^i) ≡ 1 [MOD 3*3^i] := by
  have he : (a:ℤ)^(3^i) ≡ 1 [ZMOD 3^(i+1)] := by
    induction i with
    | zero =>
      rw [pow_zero,pow_one,pow_one]
      change (a:ℤ)%3=1%3
      omega
    | succ i ih =>
      rw [pow_succ 3 i,pow_mul]
      exact cube_raise ih
  rw [← pow_succ',Nat.modEq_iff_dvd]
  push_cast
  exact he.dvd

theorem invert {M p X u k : ℕ} (hM : 0<M)
    (hi : (mult p)^M ≡ 1 [MOD 3*M])
    (hh : mult p*X ≡ (numer p)^2+mult p*M*u*k [MOD 3*M]) :
    X ≡ base p M + M*(u*k) [MOD 3*M] := by
  let I := (mult p)^(M-1)
  have hI : I*mult p ≡ 1 [MOD 3*M] := by
    dsimp [I]
    rwa [← pow_succ, Nat.sub_add_cancel hM]
  have h1 := hh.mul_left I
  rw [← mul_assoc,mul_add,show I*(mult p*M*u*k)=I*mult p*(M*(u*k)) by ring] at h1
  have h2 := (hI.mul_right X).symm.trans (h1.trans
    ((hI.mul_right (M*(u*k))).add_left (I*(numer p)^2)))
  rw [one_mul,one_mul] at h2
  exact h2

theorem read_mod {X b M k : ℕ} (hM : 0<M) (h : X ≡ b+M*k [MOD 3*M]) :
    X/M%3=(b/M+k)%3 := by
  rw [mul_comm 3 M] at h
  have he := congrArg (fun z => z/M) (show X%(M*3)=(b+M*k)%(M*3) from h)
  rwa [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ hM] at he

theorem square_lift {p q R u k D b t : ℤ} (hr : R=3*q*t)
    (hd : D= -4*p*(q*u+R*k)+3*R*b) :
    16*p^2*(q*u)^2 ≡ D^2+16*p^2*(q*R)*u*k [ZMOD 3*(q*R)] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u*(16*p^2*k-8*p*b)+t*(-4*p*k+3*b)^2,?_⟩
  rw [hd,hr]
  ring

theorem factor_polynomial {p q R u k N : ℕ} (hq : 3 ∣ q) (hr : 3*q ∣ R)
    (hn : 3*R ∣ N)
    (he : 2*(p+R*k)^2+1+4*(p+R*k)*(q*u)=N) :
    mult p*(q*u)^2 ≡ (numer p)^2+mult p*(q*R)*u*k [MOD 3*(q*R)] ∧
      q ∣ numer p ∧ (numer p/q+4*p*u)%3=0 := by
  obtain ⟨c,hc⟩ := hq
  obtain ⟨t,ht⟩ := hr
  obtain ⟨j,hj⟩ := hn
  let b := (j:ℤ)-4*c*u*k-2*q*t*(k:ℤ)^2
  have ht' : (R:ℤ)=3*q*t := by exact_mod_cast ht
  have he' : 2*((p:ℤ)+R*k)^2+1+4*(p+R*(k:ℤ))*(q*u)=3*R*(j:ℤ) := by
    exact_mod_cast he.trans hj
  have hd : (numer p:ℤ)= -4*p*((q:ℤ)*u+R*k)+3*R*b := by
    have hc' : (q:ℤ)=3*c := by exact_mod_cast hc
    dsimp [b,numer]
    linear_combination he' - 4*(R:ℤ)*k*u*hc' - 2*(R:ℤ)*k^2*ht'
  have hs := square_lift ht' hd
  have h1 : mult p*(q*u)^2 ≡ (numer p)^2+mult p*(q*R)*u*k [MOD 3*(q*R)] := by
    rw [Nat.modEq_iff_dvd]
    unfold mult
    push_cast
    exact hs.dvd
  have h2 : 3*q ∣ numer p+q*(4*p*u) := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    refine ⟨-4*(p:ℤ)*t*k+3*t*b,?_⟩
    linear_combination hd + (-4*(p:ℤ)*k+3*b)*ht'
  have hq0 : q≠0 := by
    intro hzero
    rw [hzero,mul_zero,zero_mul,add_zero] at h2
    simp [numer] at h2
  have h3 : q ∣ numer p := by
    have hh : q ∣ numer p+q*(4*p*u) := (dvd_mul_left q 3).trans h2
    have hsub := Nat.dvd_sub hh (dvd_mul_right q (4*p*u))
    rwa [Nat.add_sub_cancel] at hsub
  have hh : q*(numer p/q+4*p*u)=numer p+q*(4*p*u) := by
    rw [mul_add,Nat.mul_div_cancel' h3]
  rw [← hh,mul_comm 3 q] at h2
  exact ⟨h1,h3,Nat.mod_eq_zero_of_dvd ((mul_dvd_mul_iff_left hq0).mp h2)⟩

end Factor
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Factor.cube_raise
#print axioms HalfRuns.Factor.inverse_lift
#print axioms HalfRuns.Factor.invert
#print axioms HalfRuns.Factor.read_mod
#print axioms HalfRuns.Factor.square_lift
#print axioms HalfRuns.Factor.factor_polynomial
