import InverseZero
import CrossResult

namespace HalfRuns
namespace Inverse
open Cross

theorem Param.nonmax {t u a q n : ℕ} (p : Param t u a q) (hn : 6≤n) (hn' : n≤u) :
    2*(word u a%3^n)+9<3^n := by
  have ht := p.three
  have hg := p.gap
  obtain ⟨i,h1,h2,hi⟩ := p.omitted
  have f := fixed_face (by omega : 3≤n) p.laws.1
    (fun j hj => legal u a j (by omega))
  have h3 := f.size.2.2.1
  by_contra! h4
  have h5 : 2*(word u a%3^n)+9=3^n := by omega
  have h6 := complement_bit (J:=4) (B:=word u a%3^n) (by omega : 2*4+2*(word u a%3^n)+1=3^n)
    f.ma (show i<n by omega)
  have h7 : bit 4 i=0 := by
    have h8 := Nat.pow_le_pow_right (by decide : 0<3) h1
    rw [bit,Nat.div_eq_of_lt (by omega : 4<3^i),Nat.zero_mod]
  rw [h7,low_bit (by omega : i<n),get (by omega : i≤3*u),hi] at h6
  omega

theorem Param.unique {t u a q X s r : ℕ} (p : Param t u a q) (hc : Nat.Coprime t u)
    (hx : X%27=9) (hm : MirrorDigits (3*u+1) X) (hs : Small t X s) (hr : Small u X r) :
    s=q%2 ∧ r=a%2 ∧ X%3^(3*u+1)=word u a := by
  have ht := p.three
  have hg := p.gap
  have hu := p.upper
  obtain ⟨h,g,_⟩ := overlapping ht (by omega) hu hx hm hs hr
  obtain ⟨hy,h',g'⟩ := p.laws
  have he := low_same ht (by omega) hu hc hx hy hm (legal u a) h g h' g'
  have h1 := sign_eq h h' (sign_le hs) (by omega) (he 0 (by omega)) (he _ (by omega))
  have h2 := sign_eq g g' (sign_le hr) (by omega) (he 0 (by omega)) (he _ (by omega))
  have h3 := (representation (f:=code u a) (fun j => by unfold code;omega) (3*u+1)).1
  rw [h2] at g
  exact ⟨h1,h2,(equal_mod (extend_eq g g' (by omega) hm (legal u a) (fun i hi => he i (by omega)))).trans
    (Nat.mod_eq_of_lt h3)⟩

theorem small_congr {t X Y s : ℕ} (h : X ≡ Y [MOD 3^(3*t+1)]) :
    Small t X s ↔ Small t Y s := by
  have h1 : Sharp.km t X=Sharp.km t Y := h.mul_left ((3^t-1)^2)
  have h2 : Sharp.kp t X=Sharp.kp t Y := h.mul_left ((3^t+1)^2)
  rw [Cross.Small,Cross.Small,h1,h2]

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.Param.nonmax
#print axioms HalfRuns.Inverse.Param.unique
#print axioms HalfRuns.Inverse.small_congr
