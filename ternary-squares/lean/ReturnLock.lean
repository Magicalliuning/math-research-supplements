import InverseExact

namespace HalfRuns
namespace Inverse
open Cross

def Cell (u A j : ℕ) : Prop := u*j≤A ∧ A<u*j+u

theorem cell_level {u a : ℕ} (h : 0<u) (i : ℕ) : Cell u (arg u a i) (level u a i) := by
  have h1 := Nat.mod_add_div (arg u a i) u
  have h2 := Nat.mod_lt (arg u a i) h
  unfold Cell level
  omega

theorem Cell.step {u A B j k : ℕ} (ha : Cell u A j) (hb : Cell u B k)
    (hl : A≤B) (hr : B<A+u) : j≤k ∧ k≤j+1 := by
  unfold Cell at *
  constructor
  · by_contra! he
    have h := Nat.mul_le_mul_left u (by omega : k+1≤j)
    rw [mul_add,mul_one] at h
    omega
  · by_contra! he
    have h := Nat.mul_le_mul_left u (by omega : j+2≤k)
    rw [mul_add] at h
    omega

theorem Cell.twice {u A C j m : ℕ} (ha : Cell u A j) (hc : Cell u C m)
    (hl : 2*A≤C+2*u) (hr : C+u≤2*A) : 2*j≤m+2 ∧ m≤2*j := by
  unfold Cell at *
  constructor
  · by_contra! he
    have h := Nat.mul_le_mul_left u (by omega : m+3≤2*j)
    rw [mul_add,mul_left_comm u 2] at h
    omega
  · by_contra! he
    have h := Nat.mul_le_mul_left u (by omega : 2*j+1≤m)
    rw [mul_add,mul_one,mul_left_comm u 2] at h
    omega

/-- Three parity readings on a mechanical word force the whole inverse.
Only the edges starting at 0, t and t+1 are needed. -/
theorem lock {u a A B C D j k m n s : ℕ}
    (ha : Cell u A j) (hb : Cell u B k) (hc : Cell u C m) (hd : Cell u D n)
    (hh : a+2≤u) (he : A+a=B) (hf : C+a=D) (hg : C+2*u=2*A+a+2)
    (h0 : (1+j+s)%2=0) (h1 : (j+m+s)%2=0) (h2 : (k+n+s)%2=1) :
    u ∣ B+1 := by
  have h3 := ha.step hb (by omega) (by omega)
  have h4 := hc.step hd (by omega) (by omega)
  have h5 := ha.twice hc (by omega) (by omega)
  have h6 : (k=j ∧ n=2*j) ∨ (k=j+1 ∧ n+1=2*j) := by omega
  unfold Cell at *
  rcases h6 with ⟨hk,hn⟩|⟨hk,hn⟩ <;> rw [hk] at hb
  · rw [hn,mul_left_comm u 2] at hd
    exact ⟨j+1,by rw [mul_add,mul_one];omega⟩
  · have h := congrArg (fun z => u*z) hn
    change u*(n+1)=u*(2*j) at h
    rw [mul_add,mul_one,mul_left_comm u 2] at h
    rw [mul_add,mul_one] at hb
    omega

theorem Param.locked {u v a q t s : ℕ} (p : Param u v a q) (ht : 3≤t) (hu : t≤u)
    (h0 : (1+level v a t+s)%2=0)
    (h1 : (level v a t+level v a (t+t)+s)%2=0)
    (h2 : (level v a (t+1)+level v a (t+1+t)+s)%2=1) : t=u := by
  have h := p.hi
  have hv : 0<v := by omega
  have h3 : v ∣ arg v a (t+1)+1 := by
    refine lock (cell_level hv _) (cell_level hv _) (cell_level hv _) (cell_level hv _)
      h ?_ ?_ ?_ h0 h1 h2
    · unfold arg
      rw [mul_add,mul_one]
      omega
    · unfold arg
      rw [mul_add,mul_add a (t+1),mul_add a t 1,mul_one]
      omega
    · unfold arg
      rw [mul_add]
      omega
  have h4 := (p.carry (by omega : t+1≤2*u)).mp h3
  omega

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.cell_level
#print axioms HalfRuns.Inverse.Cell.step
#print axioms HalfRuns.Inverse.Cell.twice
#print axioms HalfRuns.Inverse.lock
#print axioms HalfRuns.Inverse.Param.locked
