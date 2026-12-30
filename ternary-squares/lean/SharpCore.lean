import SharpFace
import SharpCarry

namespace HalfRuns
namespace Sharp

theorem Face.resolve {t e A B C D : ℕ} {q c : ℤ}
    (f : Face t e A B C D)
    (he : c=A+(C:ℤ)-2*B+3^t*q) (hl : 0≤c) (hu : c≤2)
    (h0 : c=0 → (A:ℤ)≠B) (h1 : q=0 → A+C≠2*B+1) :
    c=2 ∧ A+C=2*B+2 := by
  obtain ⟨h9,hR,_,_⟩ := f.size
  have hA := f.a
  have ht : 1<(3:ℤ)^t := by exact_mod_cast (by omega : 1<3^t)
  obtain ⟨hq,hc⟩ := small_carry (A:=(A:ℤ)) (B:=(B:ℤ)) (C:=(C:ℤ)) ht (by omega) (by exact_mod_cast f.a)
    (by omega) (by exact_mod_cast f.b) (by omega) (by exact_mod_cast f.c) he hl hu
  have h2 : c≠0 := by
    intro hz
    exact h0 hz (by exact_mod_cast f.line (by omega))
  have h3 := h1 hq
  omega

theorem Face.minus {t e A B C D : ℕ} {K z : ℤ}
    (f : Face t e A B C D)
    (hp : 0<K) (hk : K<2*((3:ℤ)^t)^2)
    (h : K=A+3^t*((B:ℤ)-2*A)+((3:ℤ)^t)^2*
      (A+(C:ℤ)-2*B+3^t*(D-2*(C:ℤ)+B+3*z))) :
    A+C=2*B+2 ∧ K=A+3^t*((B:ℤ)-2*A)+2*((3:ℤ)^t)^2 := by
  obtain ⟨h9,hR,_,h3⟩ := f.size
  have hA := f.a
  have hD := f.d
  have ht : 1<(3:ℤ)^t := by exact_mod_cast (by omega : 1<3^t)
  obtain ⟨hl,hu,h0⟩ := minus_carry (A:=(A:ℤ)) (B:=(B:ℤ)) ht (by omega) (by exact_mod_cast f.a)
    (by omega) (by exact_mod_cast f.b) hp hk h
  obtain ⟨h2,he⟩ := f.resolve (q:=D-2*(C:ℤ)+B+3*z) rfl hl hu h0 (by omega)
  rw [h2] at h
  exact ⟨he,by rw [h];ring⟩

theorem Face.plus {t e A B C D J : ℕ} {K z : ℤ}
    (f : Face t e A J C D) (hj : 2*J+2*B+1=3^t)
    (hp : 0<K) (hk : K<2*((3:ℤ)^t)^2)
    (h : K=A+3^t*((B:ℤ)+2*A)+((3:ℤ)^t)^2*
      (A+(C:ℤ)+2*B+3^t*(D+2*(C:ℤ)+B+3*z))) :
    A+C=2*J+2 ∧ K=A+3^t*((B:ℤ)+2*A)+((3:ℤ)^t)^2 := by
  obtain ⟨h9,hR,_,h3⟩ := f.size
  have hA := f.a
  have hD := f.d
  have ht : 1<(3:ℤ)^t := by exact_mod_cast (by omega : 1<3^t)
  have hj' : 2*(J:ℤ)+2*B+1=3^t := by exact_mod_cast hj
  let q : ℤ := D+2*(C:ℤ)+B+3*z+1
  let c : ℤ := A+(C:ℤ)-2*J+3^t*q
  have he : (A+(C:ℤ)+2*B+3^t*(D+2*(C:ℤ)+B+3*z))=c-1 := by
    dsimp [c,q]
    linarith only [hj']
  rw [he] at h
  obtain ⟨hl,hu,h0⟩ := plus_carry (A:=(A:ℤ)) (B:=(B:ℤ)) (J:=(J:ℤ)) ht (by omega) (by exact_mod_cast f.a)
    (by omega) (by omega : 2*(B:ℤ)<3^t) hj' hp hk h
  have ht3 : 3 ∣ 3^t := dvd_pow_self 3 (by have := f.less;omega)
  have h1 : q=0 → A+C≠2*J+1 := by dsimp [q];omega
  obtain ⟨h2,he2⟩ := f.resolve (q:=q) (c:=c) rfl hl hu h0 h1
  rw [h2] at h
  exact ⟨he2,by rw [h];ring⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.Face.resolve
#print axioms HalfRuns.Sharp.Face.minus
#print axioms HalfRuns.Sharp.Face.plus
