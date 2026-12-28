import BackModel

namespace HalfRuns
namespace Back
open Inverse Cross

theorem shifted_lock {u a A B C D j k m n s : ℕ}
    (ha : Cell u A j) (hb : Cell u B k) (hc : Cell u C m) (hd : Cell u D n)
    (hh : a+1≤u) (he : A+a=B) (hf : C+a=D) (hg : C+2*u=2*A+a+1)
    (h0 : (1+j+s)%2=0) (h1 : (j+m+s)%2=0) (h2 : (k+n+s)%2=1) : False := by
  have h3 := ha.step hb (by omega) (by omega)
  have h4 := hc.step hd (by omega) (by omega)
  have h5 := ha.twice hc (by omega) (by omega)
  have h6 : (k=j ∧ n=2*j) ∨ (k=j+1 ∧ n+1=2*j) := by omega
  unfold Cell at *
  rcases h6 with ⟨hk,hn⟩|⟨hk,hn⟩ <;> rw [hk] at hb
  · rw [hn,mul_left_comm u 2] at hd
    omega
  · have h := congrArg (fun z => u*z) hn
    change u*(n+1)=u*(2*j) at h
    rw [mul_add,mul_one,mul_left_comm u 2] at h
    rw [mul_add,mul_one] at hb
    omega

theorem earlier_impossible {X t a j s b : ℕ} (ht : 3≤t) (ha : a<t)
    (hj : 3≤j) (hl : j<t) (hx : X%27=9) (h : Law j X s b)
    (hc : ∀ i, 3≤i → i≤2*t → bit X i%2=lev t a i%2) : False := by
  have h0 := h 0 (by omega)
  have h1 := h j (by omega)
  have h2 := h (j+1) (by omega)
  have hz : bit X 0=0 := by simp [bit];omega
  rw [zero_add,hz,zero_add,head,if_pos rfl,one,if_neg (by omega)] at h0
  rw [head,if_neg (by omega),if_neg (by omega),one,if_neg (by omega)] at h1
  rw [head,if_neg (by omega),if_neg (by omega),one,if_pos rfl] at h2
  have f (i : ℕ) : Cell t (num t a i) (lev t a i) := by
    have h3 := Nat.mod_add_div (num t a i) t
    have h4 := Nat.mod_lt (num t a i) (by omega : 0<t)
    unfold Cell lev
    omega
  have h3 := hc j hj (by omega)
  have h4 := hc (j+1) (by omega) (by omega)
  have h5 := hc (j+j) (by omega) (by omega)
  have h6 := hc (j+1+j) (by omega) (by omega)
  refine shifted_lock (a:=a) (s:=s) (f j) (f (j+1)) (f (j+j)) (f (j+1+j))
    (by omega) ?_ ?_ ?_ (by omega) (by omega) (by omega)
  · unfold num
    rw [mul_add,mul_one]
    omega
  · unfold num
    rw [mul_add,mul_add a (j+1),mul_add a j 1,mul_one]
    omega
  · unfold num
    rw [mul_add]
    omega

end Back
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Back.shifted_lock
#print axioms HalfRuns.Back.earlier_impossible
