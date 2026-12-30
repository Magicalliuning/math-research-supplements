import TailCarry

namespace HalfRuns
namespace Tail

theorem View.equal_blocks {a b X L i k t : ℕ} (h : View a b X L i)
    (hl : i+t+t+k≤L) (hs : (3^t)^2+1 ≡ 2*3^t [MOD b]) :
    block X i k = block X (i+t) k := by
  have h1 := h.line le_rfl (by omega : i+t+t≤L) hs
  have h2 := h.line (by omega : i≤i+k) (by omega : i+k+t+t≤L) hs
  rw [show i+k+t=i+t+k by omega,show i+t+k+t=i+t+t+k by omega] at h2
  have h3 := h.read le_rfl (by omega : i+k≤L)
  have h4 := h.read (by omega : i≤i+t) (by omega : i+t+k≤L)
  have h5 := h.read (by omega : i≤i+t+t) hl
  have hd {s : ℕ} (hj : s+k≤L) := Coupled.mirror_block h.digits hj
  refine binary_line (hd (by omega : i+k≤L)) (hd (by omega : i+t+k≤L)) (hd hl)
    (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) ?_
  apply Nat.eq_of_mul_eq_mul_left h.pos
  linear_combination h3 + h5 - 2*h4 - h1 + (3^k)*h2

theorem small_spacing {u v r s T b g : ℕ} (hb : b≤2*T*g)
    (hu : 2*u<b) (hv : 2*v<b) (he : u+T*s=v+T*r)
    (hc : r ≡ s [MOD g]) : u=v := by
  rcases lt_trichotomy r s with h|h|h
  · have hd := (Nat.modEq_iff_dvd' h.le).mp hc
    have hg := Nat.le_of_dvd (by omega : 0<s-r) hd
    have h1 := Nat.mul_le_mul_left T (by omega : g+r≤s)
    rw [mul_add] at h1
    rw [mul_assoc 2] at hb
    omega
  · rw [h] at he
    omega
  · have hd := (Nat.modEq_iff_dvd' h.le).mp hc.symm
    have hg := Nat.le_of_dvd (by omega : 0<r-s) hd
    have h1 := Nat.mul_le_mul_left T (by omega : g+s≤r)
    rw [mul_add] at h1
    rw [mul_assoc 2] at hb
    omega

/-- If b divides (3^t-1)^2, a short legal prefix of a/b forces the
linear return already, as soon as the two displayed size tests hold. -/
theorem short_return {a b X L i k t g : ℕ} (h : View a b X L i)
    (hl : i+t+t+k≤L) (hs : (3^t)^2+1 ≡ 2*3^t [MOD b])
    (hg : g ∣ b) (hr : 3^t ≡ 1 [MOD g]) (hb : b≤2*3^k*g) :
    3^t*a ≡ a [MOD b] := by
  have h0 := h.equal_blocks hl hs
  have h1 := h.read le_rfl (by omega : i+k≤L)
  have h2 := h.read (by omega : i≤i+t) (by omega : i+t+k≤L)
  rw [h0] at h1
  have hc : carry a b X (i+k) ≡ carry a b X (i+t+k) [MOD g] := by
    have hu := (h.step (by omega : i≤i+k) (by omega : i+k+t≤L)).of_dvd hg
    rw [show i+k+t=i+t+k by omega] at hu
    simpa using hu.trans (hr.mul_right (carry a b X (i+t+k)))
  have he : carry a b X i=carry a b X (i+t) :=
    small_spacing hb (h.small le_rfl (by omega))
      (h.small (by omega : i≤i+t) (by omega)) (by omega) hc
  have hf := h.step le_rfl (by omega : i+t≤L)
  rw [← he] at hf
  have ha := h.eqn le_rfl (by omega)
  rw [Nat.modEq_iff_dvd] at hf ⊢
  obtain ⟨z,hz⟩ := hf
  refine ⟨(1-(3^t:ℕ):ℤ)*(X%3^i:ℕ)+(3^i:ℕ)*z,?_⟩
  have ha' : (b:ℤ)*(X%3^i:ℕ)=a+(3^i:ℕ)*(carry a b X i:ℤ) := by exact_mod_cast ha
  rw [Nat.cast_mul] at hz ⊢
  linear_combination ((3^t:ℕ):ℤ)*ha' - ha' + ((3^i:ℕ):ℤ)*hz

end Tail
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tail.View.equal_blocks
#print axioms HalfRuns.Tail.small_spacing
#print axioms HalfRuns.Tail.short_return
