import CrossGap
import CrossMass

namespace HalfRuns
namespace Cross

theorem sum_law {X t s b m : ℕ} (h : Law t X s b) (ht : 3≤t)
    (hm : 3≤m) (hu : m≤2*t+1) :
    (mass (bit X) m+mass (fun i => bit X (i+t)) m+m*s)%2 =
      if t+1<m then 0 else 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with he|he
    · have h1 := h 0 (by omega)
      have h2 := h 1 (by omega)
      have h3 := h 2 (by omega)
      rw [one,if_neg (by omega),add_zero] at h1
      rw [one,if_neg (by omega),add_zero] at h2
      rw [one,if_neg (by omega),add_zero] at h3
      change (bit X 0+bit X (0+t)+s)%2=1 at h1
      change (bit X 1+bit X (1+t)+s)%2=b at h2
      change (bit X 2+bit X (2+t)+s)%2=b at h3
      rw [← he,if_neg (by omega)]
      simp only [mass,zero_add] at h1 ⊢
      omega
    · have hi := ih (by omega) (by omega)
      have h1 := h m (by omega)
      have h2 : head b m=0 := by rw [head,if_neg (by omega),if_neg (by omega)]
      rw [h2,zero_add] at h1
      rw [mass,mass,show mass (bit X) m+bit X m+
          (mass (fun i => bit X (i+t)) m+bit X (m+t))+(m+1)*s =
        (mass (bit X) m+mass (fun i => bit X (i+t)) m+m*s)+(bit X m+bit X (m+t)+s) by ring,
        Nat.add_mod,hi,h1]
      unfold one
      split_ifs <;> first | decide | omega

/-- The two directions and two exponents have odd determinant, including
the endpoint u=2t+1. In particular two minus signs are impossible. -/
theorem determinant {X t u s r b c : ℕ} (h : Law t X s b) (g : Law u X r c)
    (ht : 3≤t) (hu : t<u) (hr : u≤2*t+1) : (u*s+t*r)%2=1 := by
  have hd := separate h g ht hu
  have h1 := sum_law h ht (by omega) hr
  have h2 := sum_law g (by omega) ht (by omega)
  rw [if_pos (by omega)] at h1
  rw [if_neg (by omega)] at h2
  have hm := mass_add (bit X) t u
  have hn := mass_add (bit X) u t
  rw [add_comm t u] at hn
  omega

theorem minus_gap {X t u : ℕ} (ht : 3≤t) (hu : t<u) (hx : X%27=9)
    (hm : MirrorDigits (3*u+1) X) (hs : Small t X 0) (hr : Small u X 0) :
    2*t+1<u := by
  obtain ⟨b,_,h⟩ := law ht hx (fun i hi => hm i (by omega)) hs
  obtain ⟨c,_,g⟩ := law (by omega) hx hm hr
  by_contra! hl
  have he := determinant h g ht hu hl
  simp at he

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.sum_law
#print axioms HalfRuns.Cross.determinant
#print axioms HalfRuns.Cross.minus_gap
