import HalfReturn
import Solution
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Nat.Digits.Lemmas

namespace HalfRepeat

/-- Only finitely many windows in this class contain a repeated substring
whose width is at least 1/K of the total length. The starts are arbitrary. -/
theorem finite_repetitions (K : ℕ) (hK : 0<K) :
    {p : ℕ × ℕ × ℕ | SFAWindow p.1 p.2.1 p.2.2 ∧
      ∃ n i j l : ℕ, p.1=2*n ∧ 0<n ∧ Returns n p.2.1 p.2.2 ∧
        Legal n (p.2.1^2) ∧ i<j ∧ j+l≤2*n ∧ 2*n≤l*K ∧
        chunk (p.2.1^2) i l = chunk (p.2.1^2) j l}.Finite := by
  have hh := A402459ABC.a402459_exp_gcd_finite (6*K) ((2048^3)^K) (by omega)
  refine hh.subset ?_
  rintro ⟨L,x,y⟩ ⟨hw,n,i,j,l,hl,hn,hr,h,hi,hj,hk,he⟩
  change L=2*n at hl
  subst L
  refine ⟨hw,?_⟩
  obtain ⟨h1,h2,h3⟩ := hw
  rw [mul_comm 2 n,pow_mul] at h1 h2
  have hh' : 0<l := by
    by_contra! h0
    rw [show l=0 by omega,zero_mul] at hk
    omega
  have hb := finite_scale hn h1 h2 hr h hh' hi hj he
  have ht := Nat.pow_le_pow_left hb.le K
  rw [mul_pow,←pow_mul 3 l K,←pow_mul _ 12 K] at ht
  rw [show 2*(6*K)=12*K by omega]
  exact (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk).trans ht

theorem no_long_repeat (K : ℕ) (hK : 0<K) :
    ∃ L₀ : ℕ, ∀ n x y i j l : ℕ, L₀<2*n → SFAWindow (2*n) x y →
      Returns n x y → Legal n (x^2) → i<j → j+l≤2*n → 2*n≤l*K →
      chunk (x^2) i l ≠ chunk (x^2) j l := by
  obtain ⟨C,hC⟩ := ((finite_repetitions K hK).image Prod.fst).bddAbove
  refine ⟨C,?_⟩
  intro n x y i j l hl hw hr hd hij hjl hk he
  apply hl.not_ge
  exact hC ⟨(2*n,x,y),⟨hw,n,i,j,l,rfl,by omega,hr,hd,hij,hjl,hk,he⟩,rfl⟩

theorem from_word {w : List ℕ} {n x y : ℕ} (hw : w.length=2*n)
    (ht : w.getLast?=some 1) (hd : ∀ d∈w,d≤1) (hx : Nat.ofDigits 3 w=x^2)
    (hy : Nat.ofDigits 3 (w.map (·+1))=y^2) :
    SFAWindow (2*n) x y ∧ Legal n (x^2) := by
  have top (v : List ℕ) (ht : v.getLast?=some 1) :
      3^v.length ≤ 3*Nat.ofDigits 3 v := by
    induction v with
    | nil => simp at ht
    | cons a v ih =>
      cases v with
      | nil => simp at ht; simp [ht,Nat.ofDigits]
      | cons e v =>
        have hh := ih (by simpa using ht)
        rw [List.length_cons,Nat.ofDigits_cons,pow_succ]
        omega
  have read (v : List ℕ) (h : ∀ d∈v,d≤1) :
      2*Nat.ofDigits 3 (v.map (·+1))+1=2*Nat.ofDigits 3 v+3^v.length ∧
      2*Nat.ofDigits 3 v < 3^v.length ∧ Legal v.length (Nat.ofDigits 3 v) := by
    induction v with
    | nil => simp [Legal,Nat.ofDigits]
    | cons a v ih =>
      have hh := h a (by simp)
      obtain ⟨h1,h2,h3⟩ := ih (fun d e => h d (by simp [e]))
      rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
      refine ⟨by omega,by omega,?_⟩
      intro i hi
      cases i with
      | zero => rw [pow_zero,Nat.div_one];omega
      | succ i =>
        rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
          Nat.div_eq_of_lt (by omega : a<3),zero_add]
        exact h3 i (by omega)
  have hu := top w ht
  have hr := read w hd
  rw [hw,hx] at hu
  rw [hw,hx,hy] at hr
  exact ⟨⟨hr.1,hr.2.1,hu⟩,fun i hi => hr.2.2 i (by omega)⟩

theorem word_bound {w : List ℕ} {n x y i j l : ℕ} (hw : w.length=2*n)
    (ht : w.getLast?=some 1) (hd : ∀ d∈w,d≤1) (hx : Nat.ofDigits 3 w=x^2)
    (hy : Nat.ofDigits 3 (w.map (·+1))=y^2) (hr : Returns n x y)
    (hl : 0<l) (hi : i<j) (hj : j+l≤2*n)
    (eq : chunk (Nat.ofDigits 3 w) i l=chunk (Nat.ofDigits 3 w) j l) :
    3^l < 2048^3 * (Nat.gcd x y)^12 := by
  obtain ⟨⟨he,hs,_⟩,h⟩ := from_word hw ht hd hx hy
  rw [mul_comm 2 n,pow_mul] at he hs
  rw [hx] at eq
  exact finite_scale (by omega) he hs hr h hl hi hj eq

end HalfRepeat
