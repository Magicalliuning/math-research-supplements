import RotateSum
import CrossSlope

namespace HalfRuns
namespace Cyclic
open Cross Inverse

theorem clean_period {X s u t : ℕ} (hu : 3≤u) (ht : t<u) (hs : s=0)
    (g : Law u X s 1) : ∀ i<t, clean X 1 (i+u)=clean X 1 i := by
  intro i hi
  have h1 := clean_law g hu (show i≤2*u by omega)
  rw [one,if_neg (by omega),hs] at h1
  unfold clean at *
  omega

theorem clean_add {X u t : ℕ} (ht : 3≤t) (hu : u<2*t)
    (hx : X%27=9) (h : Law t X 1 1) :
    ∀ i<u, clean X 1 i+clean X 1 (i+t)+one (t+1) i=1 := by
  intro i hi
  have h1 := clean_law h ht (show i≤2*t by omega)
  by_cases he : i=t+1
  · subst i
    rw [one,if_pos rfl] at h1 ⊢
    have h2 := clean_law h ht (show 1≤2*t by omega)
    rw [add_comm 1 t,one,if_neg (by omega)] at h2
    have h3 : clean X 1 1=1 := by
      have h4 : bit X 1=0 := by simp [bit];omega
      rw [clean,h4]
      decide
    rw [h3] at h2
    unfold clean at h1 h2 ⊢
    omega
  · rw [one,if_neg he] at h1 ⊢
    unfold clean at h1 ⊢
    omega

theorem first_equal {X u : ℕ} (hu : 3≤u) (hx : X%27=9) (hu' : MirrorDigits u X) :
    X%3^u=Inverse.repr (clean X 1) u+5 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hu
  rw [← value_repr,hk,glue (value X) 3 k,glue (clean X 1) 3 k]
  have he : ∀ i<k, value X (i+3)=clean X 1 (i+3) := by
    intro i _
    have hm : bit X (i+3)≤1 := by
      have ho := mirror_iff.mp hu' (i+3) (by omega)
      exact ho
    rw [clean,head,if_neg (by omega),if_neg (by omega),add_zero,Nat.mod_eq_of_lt (by omega : bit X (i+3)<2)]
    rfl
  have h1 : bit X 0=0 := by simp [bit];omega
  have h2 : bit X 1=0 := by simp [bit];omega
  have h3 : bit X 2=1 := by norm_num [bit];omega
  have h4 : Inverse.repr (clean X 1) 3=4 := by norm_num [Inverse.repr,clean,head,h1,h2,h3]
  rw [weighted (f:=fun i => value X (i+3)) (g:=fun i => clean X 1 (i+3)) he,
    value_repr,h4]
  norm_num
  omega

theorem add_value {X u t : ℕ} (ht : 3≤t) (hu : t+2≤u) (hr : u<2*t)
    (hx : X%27=9) (h : Law t X 1 1) :
    Inverse.repr (clean X 1) u+Inverse.repr (fun i => clean X 1 (i+t)) u+3^(t+1)=
      Inverse.repr (fun _ => 1) u := by
  have he := weighted (f:=fun i => clean X 1 i+clean X 1 (i+t)+one (t+1) i)
    (g:=fun _ => 1) (clean_add ht hr hx h)
  rw [add,add,unit,if_pos (by omega)] at he
  exact he

end Cyclic
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cyclic.clean_period
#print axioms HalfRuns.Cyclic.clean_add
#print axioms HalfRuns.Cyclic.first_equal
#print axioms HalfRuns.Cyclic.add_value
