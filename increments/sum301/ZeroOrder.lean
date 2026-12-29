import Significant
import Returns

/-!
# Reading decimal orders at cuts
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301.ZeroOrder
open Crossings OMA.S_oeis_a301743

def Exact (x t : ℕ) := 10^t ∣ x ∧ ¬ 10^(t+1) ∣ x

theorem exists_order (x : ℕ) (hp : 0<x) : ∃ t, Exact x t := by
  obtain ⟨t,y,h,e⟩ := peel x hp
  refine ⟨t,⟨y,h⟩,?_⟩
  rw [h,pow_succ]
  intro dv
  exact e (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by positivity) dv))

theorem unique {x t u : ℕ} (ht : Exact x t) (hu : Exact x u) : t=u := by
  rcases lt_trichotomy t u with h|h|h
  · exact (ht.2 ((Nat.pow_dvd_pow 10 h).trans hu.1)).elim
  · exact h
  · exact (hu.2 ((Nat.pow_dvd_pow 10 h).trans ht.1)).elim

theorem low_sum {x y t u : ℕ} (hx : Exact x t) (hy : Exact y u) (lt : t<u) :
    Exact (x+y) t := by
  have h := (Nat.pow_dvd_pow 10 lt).trans hy.1
  exact ⟨dvd_add hx.1 ((Nat.pow_dvd_pow 10 lt.le).trans hy.1),
    fun he => hx.2 ((Nat.dvd_add_iff_left h).mpr he)⟩

theorem preserved {x t : ℕ} (hx : Exact x t) (hp : 0<x) (U : List ℕ) :
    Exact (V (U ++ D x)) t := by
  have hl : t < (D x).length := by
    simp only [D,List.length_reverse]
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (Nat.le_of_dvd hp hx.1)
  rw [concat,eval_digits]
  exact ⟨dvd_add hx.1 (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 hl.le) _),
    fun h => hx.2 ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 hl) _)).mpr h)⟩

theorem separate {x y : ℕ} (U W : List ℕ)
    (eq : U ++ D (x+y) = W ++ D x) : 10^(D x).length ∣ y := by
  have div : 10^(D x).length ∣ 10^(D (x+y)).length :=
    Nat.pow_dvd_pow 10 (len_mono (Nat.le_add_right _ _))
  have h := congrArg V eq
  rw [concat,concat,eval_digits,eval_digits] at h
  have e : y+10^(D (x+y)).length*V U = 10^(D x).length*V W := by omega
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left div (V U))).mpr
  rw [e]; exact dvd_mul_right _ _

/-- If one summand has room for the other in its final zeroes,
a cut before any nonzero digit of the larger summand survives. -/
theorem keep {p x y d : ℕ} {v : List ℕ} (hp : 0 < y)
    (he : D y = D p ++ d::v) (hd : d ≠ 0) (div : 10^(D x).length ∣ y) :
    ∃ w, D (x+y) = D p ++ d::w := by
  obtain ⟨z,hz⟩ := div
  have h0 : 0 < z := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hz;omega)
  rw [hz] at he ⊢
  have hs := inside_core h0 hd he
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (k:=(D x).length)
    (n:=0) (by decide) h0
  simp only [Nat.digits_zero,List.length_nil,Nat.zero_add,List.nil_append] at h
  have hy : D (10^(D x).length*z) = D z ++ List.replicate (D x).length 0 := by
    unfold D at *
    rw [←h,List.reverse_append,List.reverse_replicate]
  have short : D p ++ [d] <+: D (10^(D x).length*z) := ⟨v,by rw [he];simp⟩
  have whole : D z <+: D (10^(D x).length*z) := ⟨_,hy.symm⟩
  have pre : D p ++ [d] <+: D z := by
    rcases List.prefix_or_prefix_of_prefix short whole with h1|h1
    · exact h1
    · have len := h1.length_le
      rw [h1.eq_of_length (by simp only [List.length_append,List.length_singleton] at len ⊢;omega)]
  have concat_eq : D (x+10^(D x).length*z) = D z ++ D x := by
    unfold D
    rw [List.length_reverse,←Nat.digits_append_digits (by decide : 0<10),List.reverse_append]
  obtain ⟨u,hu⟩ := pre
  exact ⟨u++D x,by rw [concat_eq,←hu];simp⟩

/-- Ignore finitely many early indices to make tail uniqueness global. -/
theorem unique_tail {v : ℕ → ℕ} {N : ℕ}
    (un : ∀ i ≥ N, ∀ j ≥ N, v i=v j → i=j) :
    ∃ K, ∀ i ≥ K, ∀ j, v i=v j → i=j := by
  classical
  let f := fun t => v (N+t)
  have inj : Function.Injective f := by
    intro i j e
    have := un (N+i) (by omega) (N+j) (by omega) e
    omega
  obtain ⟨B,hB⟩ := late_large inj ((Finset.range N).sup v + 1)
  refine ⟨N+B,?_⟩
  intro i hi j e
  by_cases hj : N ≤ j
  · exact un i (by omega) j hj e
  have low : v j ≤ (Finset.range N).sup v := Finset.le_sup
    (Finset.mem_range.mpr (by omega : j<N))
  have high := hB (i-N) (by omega)
  unfold f at high
  rw [Nat.add_sub_of_le (by omega : N ≤ i)] at high
  omega

end Sum301.ZeroOrder
