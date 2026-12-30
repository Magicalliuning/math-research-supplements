import SlopeBridge
import Mathlib.Data.Nat.Digits.Lemmas

namespace TwoPowers

theorem inputs {w : List ℕ} (hb : ∀ i ∈ w, i≤1) :
    2*Nat.ofDigits 3 (w.map (·+1))+1=2*Nat.ofDigits 3 w+3^w.length ∧
    2*Nat.ofDigits 3 w<3^w.length ∧ legal w.length (Nat.ofDigits 3 w) := by
  induction w with
  | nil =>
    refine ⟨by simp,by simp,?_⟩
    intro k hk
    simp
  | cons d w ih =>
    have hd := hb d (by simp)
    obtain ⟨h1,h2,h3⟩ := ih (fun i h => hb i (by simp [h]))
    rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
    refine ⟨by omega,by omega,?_⟩
    intro k hk
    cases k with
    | zero => simp [Nat.mod_one]
    | succ k =>
      have hh := h3 k (by omega)
      rw [pow_succ']
      have hs := Nat.mod_add_div ((d+3*Nat.ofDigits 3 w)%(3*3^k)) 3
      rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,
        Nat.add_mul_div_left _ _ (by decide : 0<3),Nat.div_eq_of_lt (by omega : d<3),
        zero_add] at hs
      omega

theorem leading {w : List ℕ} (h : w.getLast?=some 1) :
    3^w.length ≤ 3*Nat.ofDigits 3 w := by
  induction w with
  | nil => simp at h
  | cons d w ih =>
    cases w with
    | nil => simp at h; simp [h,Nat.ofDigits]
    | cons i w =>
      have hh := ih (by simpa using h)
      rw [List.length_cons,Nat.ofDigits_cons,pow_succ]
      omega

theorem word {w : List ℕ} {x y t u : ℕ} {ε : ℤ} (hd : ∀ i ∈ w, i≤1)
    (h : w.getLast?=some 1) (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (he : ε=1 ∨ ε= -1) (ht : 0<t) (hu : t<u) :
    ¬(3:ℤ)^w.length ∣ form t u x y ε := by
  have hs := inputs hd
  have hl := leading h
  rw [hx,hy] at hs
  rw [hx] at hl
  exact no_form ⟨hs.1,hl,hs.2.1,hs.2.2⟩ he ht hu

end TwoPowers
