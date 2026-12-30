import JoinCounting
import Mathlib.Tactic.Ring

/-! The additive count identity and 2-adic height constraint for a
half-connected graph which remains half after a two-terminal extension. -/
open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Join

variable {k l n : ℕ} {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}
variable {a b : Fin k} {c d : Fin l} {H : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}

theorem extension_counts (F : Frame f g a b c d) (hd : Disjoint (H.map f) (K.map g))
    (hH : IsHalfConnected H) (hG : IsHalfConnected (H.map f ⊔ K.map g)) :
    2 ^ H.edgeSet.ncard * ((splitSet K c d).ncard + connectingCount K) +
      2 * (splitSet H a b).ncard * connectingCount K = 2^H.edgeSet.ncard * 2^K.edgeSet.ncard := by
  have hc := joined_counts F hd
  rw [← split_plus_connected, ← split_plus_connected] at hc
  have hx : connectingCount (H.map f ⊔ K.map g) =
      connectingCount H * ((splitSet K c d).ncard + connectingCount K) +
        (splitSet H a b).ncard * connectingCount K := by
    have cancel {x y : ℕ} (e : x + (splitSet H a b).ncard * (splitSet K c d).ncard =
        y + (splitSet H a b).ncard * (splitSet K c d).ncard) : x=y := Nat.add_right_cancel e
    apply cancel
    rw [hc]
    ring
  unfold IsHalfConnected at hG hH
  rw [← joined_total hd, ← hG, hx, ← hH]
  ring

private lemma factor_two {x y : ℕ} (h : x < y) : ∃ z : ℕ, 2^y = 2^x * (2*z) := by
  refine ⟨2^(y-x-1), ?_⟩
  rw [← pow_succ', ← pow_add, show x+(y-x-1+1) = y by omega]

private lemma cannot_drop {x y Z Q : ℕ} (h : x < y) (hq : Q%2=1)
    (he : 2^y*Z + 2^x*Q = 2^y*2^x) : False := by
  obtain ⟨t,ht⟩ := factor_two h
  rw [ht, Nat.mul_assoc (2^x) (2*t) Z, ← Nat.mul_add, Nat.mul_assoc (2^x) (2*t) (2^x)] at he
  have hr := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos x) he
  rw [Nat.mul_assoc 2 t Z, Nat.mul_assoc 2 t (2^x)] at hr
  omega

private lemma equal_power {x y Z Q : ℕ} (hz : Z%2=1) (hq : Q%2=1)
    (he : 2^y*Z + 2^x*Q = 2^y*2^x) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (cannot_drop h hq he).elim
  · exact h
  · rw [add_comm,mul_comm (2^y) (2^x)] at he
    exact (cannot_drop h hz he).elim

theorem height {M N E B C D P Z h u z : ℕ}
    (hm : 0 < M) (hn : 0 < N) (hh : 2 ≤ h) (hu : 1 ≤ u)
    (hd : D%2=1) (hp : P%2=1) (hz : Z%2=1)
    (he : M*D = E*2^h) (hc : N*P = C*2^u) (hb : N*Z = B*2^z)
    (hex : M*(B+C)+2*E*C = M*N) :
    z = h+u-1 ∧ 2*h ≤ h+z ∧ (h+z=2*h ↔ u=1) := by
  have ho : 2^h = 2 * 2^(h-1) := by rw [← pow_succ',show h-1+1=h by omega]
  rw [ho] at he
  have odd : ((2^(h-1)+D)*P)%2 = 1 := by
    have even : 2^(h-1)%2 = 0 := by
      rw [show h-1=(h-2)+1 by omega,pow_succ,Nat.mul_mod_left]
    rw [Nat.mul_mod,Nat.add_mod,even,hd,hp]
  have hs : 2^(h+u-1)*Z + 2^z*((2^(h-1)+D)*P) = 2^(h+u-1)*2^z := by
    rw [show h+u-1=h-1+u by omega, pow_add]
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hn)
    calc
      _ = M*2^(h-1)*2^u*(N*Z) + 2^z*(M*2^(h-1)+M*D)*(N*P) := by ring
      _ = (M*(B+C)+2*E*C)*(2^(h-1)*2^u*2^z) := by rw [he,hb,hc]; ring
      _ = _ := by rw [hex]
  have := equal_power hz odd hs
  omega

theorem extension_height {D P Z h u z : ℕ}
    (F : Frame f g a b c d) (hd : Disjoint (H.map f) (K.map g))
    (hH : IsHalfConnected H) (hG : IsHalfConnected (H.map f ⊔ K.map g))
    (hh : 2 ≤ h) (hu : 1 ≤ u) (hD : D%2=1) (hP : P%2=1) (hZ : Z%2=1)
    (he : 2^H.edgeSet.ncard*D = (splitSet H a b).ncard*2^h)
    (hc : 2^K.edgeSet.ncard*P = connectingCount K*2^u)
    (hb : 2^K.edgeSet.ncard*Z = (splitSet K c d).ncard*2^z) :
    z = h+u-1 ∧ 2*h ≤ h+z ∧ (h+z=2*h ↔ u=1) :=
  height (Nat.two_pow_pos _) (Nat.two_pow_pos _) hh hu hD hP hZ he hc hb
    (extension_counts F hd hH hG)

#print axioms extension_counts
#print axioms extension_height

end OMA.S_half_connected_spanning_subgraphs.Join
