import Suffix
/-!
# A projected start in every family closed under shifts and inverse decimation

Liuning Peng (Magicalliuning), with OpenAI Codex.
This generalizes the periodic-orbit argument of @Ho2ru (A303462 board 2663211).
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Lower bound on the *actual* inventory. Every binary free assignment to a
suffix yields a distinct term because suffixes of equal length can be read back. -/
theorem many {k x n : ℕ} (left : cut k + 1 < 2*x)
    (right : 2*(x+n)+1 < cut (k+1)) : 2^n ≤ k := by
  let write (f : Fin n → Fin 2) (j : ℕ) : ℕ := if h : j/2 < n then (f ⟨j/2,h⟩).val else 0
  have ex (f : Fin n → Fin 2) : ∃ i : Fin k, ∃ o, o + (2*n+2) = (W i.val).length ∧
      ∀ a : Fin n, (W i.val).getD (o+2*a.val) 0 = (f a).val := by
    have bd (j : ℕ) : write f j < 10 := by
      unfold write
      split
      · rename_i h
        exact lt_trans (f ⟨j/2,h⟩).isLt (by decide)
      · decide
    obtain ⟨i,hi,o,he,_,H⟩ := lift left right (write f) bd
    refine ⟨⟨i,hi⟩,o,he,?_⟩
    intro a
    change (W i).getD (o+2*a.val) 0 = _
    rw [H _ (by omega),if_pos (by omega)]
    simp [write,a.isLt]
  choose atIndex off h using ex
  have inj : Function.Injective atIndex := by
    intro f g eq
    have a := (h f).1
    rw [eq] at a
    have b := (h g).1
    have eo : off f = off g := by omega
    funext j
    apply Fin.ext
    rw [←(h f).2 j,←(h g).2 j,eq,eo]
  simpa using Fintype.card_le_of_injective atIndex inj

def Shadow (F : (ℕ → ℕ) → Prop) (x n : ℕ) : Prop :=
  ∃ f, F f ∧ ∀ j < n, D (x+j) = f j

def headAt (k : ℕ) := (cut k+1)/2

structure Rays (F : (ℕ → ℕ) → Prop) : Prop where
  nonempty : ∃ f, F f
  decimal : ∀ f, F f → ∀ j, f j < 10
  shift : ∀ f, F f → ∀ s : ℕ, F (fun j => f (s+j))
  inflate : ∀ f, F f → ∃ g, F g ∧ ∀ j, g (2*j+1) = f j

variable {F : (ℕ → ℕ) → Prop}

/-- A late factor avoiding the designated projected cuts expands. Only a fixed
margin is lost and the end of the new factor is at most twice the old end. -/
theorem expand (A : Rays F) {B h x d c : ℕ} (hc : c = cut B+h+5)
    (bad : ∀ k ≥ B, ¬ Shadow F (headAt k) h)
    (late : cut B ≤ x) (block : Shadow F x (2*c+d)) :
    2^d ≤ 2*x ∧ ∃ y ≥ cut B, y+(2*c+2*d) ≤ 2*(x+(2*c+d)) ∧
      Shadow F y (2*c+2*d) := by
  obtain ⟨f,hf,e⟩ := block
  obtain ⟨k,hk,hr⟩ := locate (2*x)
  have hB : B ≤ k+1 := by
    by_contra! hn
    have := mono.monotone hn.le
    omega
  have gap : x + (2*c+d) < headAt (k+1) + h := by
    by_contra! hn
    apply bad (k+1) hB
    let s := headAt (k+1)-x
    refine ⟨_,A.shift _ hf s,?_⟩
    intro j hj
    have hs : headAt (k+1) = x+s := by unfold s headAt;omega
    rw [hs,Nat.add_assoc]
    exact e _ (by omega)
  unfold headAt at gap
  let s := cut B+2
  let z := x+s
  let n := c+d
  have left : cut k+1 < 2*z := by unfold z s; omega
  have right : 2*(z+n)+1 < cut (k+1) := by unfold z s n; omega
  have count : 2^d ≤ 2*x :=
    (Nat.pow_le_pow_right (by decide) (by unfold n;omega : d ≤ n)).trans
      ((many left right).trans ((show k ≤ cut k from longer_tape k).trans hk))
  obtain ⟨g,hg,eg⟩ := A.inflate _ (A.shift _ hf s)
  obtain ⟨i,ik,o,len,eo,hw⟩ := lift left right g (A.decimal _ hg)
  have endi := mono.monotone (show i+1 ≤ k by omega)
  rw [add] at endi
  refine ⟨count,cut i+o,?_,?_,g,hg,?_⟩
  · unfold z s at eo;omega
  · unfold n at len; omega
  intro j hj
  have lj : j < 2*n+2 := by unfold n;omega
  rw [Nat.add_assoc,digit _ _ (by omega),hw _ lj]
  split
  · rfl
  · have gj : g j = f (s+j/2) := by
      have E := eg (j/2)
      rw [show 2*(j/2)+1=j by omega] at E
      exact E
    rw [gj,show z + j/2 = x+(s+j/2) by unfold z;omega]
    exact e _ (by unfold s; omega)

/-- Arbitrarily late projected starts realize arbitrarily long prefixes
from the family. Which ray, and which parity, may depend on the cut. -/
theorem projected (A : Rays F) (B h : ℕ) :
    ∃ k ≥ B, Shadow F (headAt k) h := by
  by_contra! bad
  let c := cut B+h+5
  obtain ⟨f,hf⟩ := A.nonempty
  obtain ⟨i,hi,o,ho,hw⟩ := every_suffix (2*c+1) f (A.decimal _ hf) B
  let C := cut i+o+(2*c+1)
  have build (m : ℕ) : ∃ d ≥ m+1, ∃ x ≥ cut B, x+(2*c+d) ≤ C*d ∧ Shadow F x (2*c+d) := by
    induction m with
    | zero =>
      have := mono.monotone hi
      refine ⟨1,le_rfl,cut i+o,by omega,by simp [C],f,hf,?_⟩
      intro j hj
      rw [Nat.add_assoc,digit _ _ (by omega),hw j hj]
    | succ m ih =>
      obtain ⟨d,hd,x,hx,hc,H⟩ := ih
      obtain ⟨y,hy,le,hh⟩ := (expand A rfl bad hx H).2
      exact ⟨2*d,by omega,y,hy,by rw [show C*(2*d) = 2*(C*d) by ring];omega,hh⟩
  obtain ⟨d,hd,x,hx,hc,H⟩ := build (8*C+4)
  have lo := (expand A rfl bad hx H).1
  have u : d/2+1 ≤ 2^(d/2) := Nat.lt_two_pow_self
  have sq : (d/2+1)^2 ≤ 2^d := by
    have t := Nat.pow_le_pow_left u 2
    rw [←pow_mul] at t
    exact t.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : d ≤ 2*(d/2+1) := by omega
  have h2 : 4*C < d/2+1 := by omega
  nlinarith [Nat.mul_le_mul_left C h1, Nat.mul_lt_mul_of_pos_right h2 (show 0 < d/2+1 by omega)]
end
end Suffix303
#print axioms Suffix303.many
#print axioms Suffix303.projected
