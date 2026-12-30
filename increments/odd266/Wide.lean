import Repair

/-!
# A bounded multiple of the full square: cutting and repairing
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
At scale B and fixed J, the carry out of the second block is at most J.
Cutting at that many possible carry values reduces the discrepancy
to one of -1, 0, 1. This keeps enough information to reconstruct both
quotients, with a two-bit tag as in Repair.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191

lemma head_even {r w : ℕ} (h : IsFibbinary w)
    (hh : 2^(r+1) ≤ 3*(w%2^(r+1))) : (w/2^(r+1))%2 = 0 := by
  obtain ⟨hl,_,hs⟩ := (split_at w r).mp h
  rcases hs with hs|hs
  · have hb := leading r _ hs hl
    rw [pow_succ'] at hh hb
    omega
  · exact hs

lemma one_error {s b c r : ℕ} (hc : c ≤ 2^(r+1))
    (ha : IsFibbinary (s+c)) (hb : IsFibbinary b) :
    let J := 2^(r+1)
    let X := (s+c)/J
    let Y := b/J
    let q := (s+b)/J
    X+Y ≤ q+1 ∧ q ≤ X+Y+1 ∧ (q = X+Y+1 → X%2 = 0 ∧ Y%2 = 0) := by
  let J := 2^(r+1)
  let X := (s+c)/J
  let Y := b/J
  let q := (s+b)/J
  let x := (s+c)%J
  let y := b%J
  let v := (s+b)%J
  have hJ : 0 < J := by unfold J;positivity
  have hx : x < J := Nat.mod_lt _ hJ
  have hy : y < J := Nat.mod_lt _ hJ
  have hv : v < J := Nat.mod_lt _ hJ
  have e1 : J*X+x = s+c := Nat.div_add_mod _ _
  have e2 : J*Y+y = b := Nat.div_add_mod _ _
  have e3 : J*q+v = s+b := Nat.div_add_mod _ _
  change c ≤ J at hc
  change X+Y ≤ q+1 ∧ q ≤ X+Y+1 ∧ (q = X+Y+1 → X%2 = 0 ∧ Y%2 = 0)
  refine ⟨?_,?_,?_⟩
  · have h : J*(X+Y) < J*(q+2) := by rw [mul_add,mul_add];omega
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  · have h : J*q < J*(X+Y+2) := by rw [mul_add,mul_add];omega
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  intro he
  rw [he,mul_add,mul_add,mul_one] at e3
  have hx' : 3*x < 2*J := leading _ _ hx ((split_at _ r).mp ha).1
  have hy' : 3*y < 2*J := leading _ _ hy ((split_at _ r).mp hb).1
  have h1 : J ≤ 3*x := by omega
  have h2 : J ≤ 3*y := by omega
  exact ⟨head_even ha h1,head_even hb h2⟩

def high (B z : ℕ) := z/B + (z%B + z/B)/B

lemma high_recovers {B z w : ℕ} (he : high B z = high B w) (hb : z%B = w%B) : z=w := by
  apply assemble hb
  unfold high at he
  rw [hb] at he
  rcases lt_trichotomy (z/B) (w/B) with hh|hh|hh
  · have := Nat.div_le_div_right (Nat.add_le_add_left hh.le (w%B)) (c := B)
    omega
  · exact hh
  · have := Nat.div_le_div_right (Nat.add_le_add_left hh.le (w%B)) (c := B)
    omega

lemma high_bounds {B z J : ℕ} (hp : 0 < B) (ht : z ≤ J * B^2) :
    z/B ≤ J*B ∧ (z%B+z/B)/B ≤ J ∧ high B z ≤ 2*J*B := by
  have hs : z/B ≤ J*B := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show J*B^2=B*(J*B) by ring] at ht
    exact (Nat.mul_div_le _ _).trans ht
  have hb := Nat.mod_lt z hp
  have hc : (z%B+z/B)/B ≤ J := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul]
    omega
  have := Nat.le_mul_of_pos_right J hp
  unfold high
  rw [mul_assoc 2 J B]
  exact ⟨hs,hc,by omega⟩

/-- Three adjacent block tests forced by the shifted product. -/
lemma certified {B z n : ℕ} (hB : B = 2^(n+1)) (hf : IsFibbinary ((B+1)*z)) :
    IsFibbinary (z%B) ∧ IsFibbinary ((z/B+z%B)%B) ∧ IsFibbinary (high B z) := by
  have hp : 0 < B := by rw [hB];positivity
  have he : (B+1)*z = z%B+B*(z/B+z%B + B*(z/B)) := by
    calc
      _ = (B+1)*(z%B+B*(z/B)) := congrArg ((B+1) * ·) (Nat.mod_add_div _ _).symm
      _ = _ := by ring
  rw [he] at hf
  have hbl : z%B < 2^(n+1) := by rw [← hB];exact Nat.mod_lt _ hp
  have hh : IsFibbinary (z%B) ∧ IsFibbinary (z/B+z%B+B*(z/B)) := by
    let t := z/B+z%B + B*(z/B)
    have hf' : IsFibbinary (z%B+2^(n+1)*t) := by rw [← hB];exact hf
    exact ⟨((blocks t hbl).mp hf').1,((blocks t hbl).mp hf').2.1⟩
  have htail := (split_at _ n).mp hh.2
  rw [← hB,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp] at htail
  refine ⟨hh.1,htail.1,?_⟩
  unfold high
  rw [add_comm (z%B),add_comm]
  exact htail.2.1

lemma window_three {B z r k : ℕ}
    (hB : 2^(r+1)*2^(k+3) ∣ B)
    (hf : IsFibbinary ((z/B+z%B)%B)) :
    IsFibbinary (((z/B+z%B)/2^(r+1))%2^(k+3)) := by
  let m := z/B+z%B
  let J := 2^(r+1)
  let L := 2^(k+3)
  have he : IsFibbinary (m%(J*L)) := by
    rw [← Nat.mod_mod_of_dvd _ hB]
    rw [← pow_add]
    exact truncate _ _ hf
  have hd := ((split_at _ r).mp he).2.1
  change IsFibbinary ((m%(J*L))/J) at hd
  rw [Nat.mod_mul_right_div_self] at hd
  exact hd

end Odd266.Reflect
