import SharpFace

namespace HalfRuns
namespace Sharp

/-- In the small-residue branch all quantities besides A cancel in
the extremum. Equality determines the lowest block as well. -/
theorem minus_lower {T R A B K : ℤ} (hr : 9≤R) (ha : R≤A)
    (ht : 2*A+R≤T) (hs : A≤B ∨ 2*B+R+1=2*A)
    (he : K=A+T*(B-2*A)+2*T^2) :
    3*T^2≤2*K+R ∧ (3*T^2=2*K+R → 2*A+R=T ∧ 2*B+R+1=2*A) := by
  rcases hs with h|h
  · have hh := mul_pos (by omega : 0<T) (by omega : 0<T-4*A+2*B)
    have hp : 3*T^2<2*K+R := by nlinarith only [hh,he,hr,ha]
    exact ⟨hp.le,by omega⟩
  · have hh := congrArg (fun z => T*z) h
    have hi : 2*K+R-3*T^2=(T-1)*(T-2*A-R) := by nlinarith only [hh,he]
    have hm := mul_nonneg (by omega : 0≤T-1) (by omega : 0≤T-2*A-R)
    refine ⟨by omega,fun hg => ⟨?_,h⟩⟩
    by_contra hn
    have hp := mul_pos (by omega : 0<T-1) (by omega : 0<T-2*A-R)
    omega

theorem plus_lower {T R A B J K : ℤ} (hr : 9≤R) (ha : R≤A) (ht : 2*A+R≤T)
    (hj : 2*J+2*B+1=T)
    (hs : (A≤J ∧ 6*J+3≤6*A+R) ∨ 2*J+R+1=2*A)
    (he : K=A+T*(B+2*A)+T^2) :
    9*T^2+5*R*T+6*R≤6*K ∧
      (9*T^2+5*R*T+6*R=6*K → A=R ∧ 6*J+3=6*A+R) := by
  have h1 : 0≤12*A-6*J-5*R-3 := by omega
  have hm := mul_nonneg (by omega : 0≤T) h1
  have hh := congrArg (fun z => T*z) hj
  have hi : 6*K-(9*T^2+5*R*T+6*R)=6*(A-R)+T*(12*A-6*J-5*R-3) := by
    nlinarith only [he,hh]
  refine ⟨by omega,?_⟩
  intro h
  have haa : A=R := by omega
  refine ⟨haa,?_⟩
  by_contra hn
  have hp := mul_pos (by omega : 0<T) (by omega : 0<12*A-6*J-5*R-3)
  omega

theorem outside {T R K : ℤ} (hr : 9≤R) (ht : 3*R≤T) (hk : 2*T^2≤K) :
    3*T^2<2*K+R ∧ 9*T^2+5*R*T+6*R<6*K := by
  have h1 := mul_le_mul_of_nonneg_right ht (by omega : 0≤T)
  have h2 := mul_nonneg (by omega : 0≤T-9) (by omega : 0≤T)
  constructor <;> nlinarith only [hk,h1,h2,ht,hr]

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.minus_lower
#print axioms HalfRuns.Sharp.plus_lower
#print axioms HalfRuns.Sharp.outside
