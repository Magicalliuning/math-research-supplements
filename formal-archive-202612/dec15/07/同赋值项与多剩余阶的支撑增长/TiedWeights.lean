import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
open Finset

namespace TiedWeights
variable {K F Γ ι κ : Type*} [Field K] [Field F] [Algebra K F]
  [LinearOrderedCommGroupWithZero Γ] [Fintype ι] [Fintype κ]

theorem tied (v : Valuation F Γ) (f : κ → F)
    (hs : ∑ i, f i = 0) (h : ∃ i, v (f i) ≠ 0) :
    ∃ i j, i ≠ j ∧ v (f i) ≠ 0 ∧ v (f i) = v (f j) ∧
      ∀ k, v (f k) ≤ v (f i) := by
  classical
  obtain ⟨k,hk⟩ := h
  obtain ⟨i,hi,hm⟩ := univ.exists_max_image (fun l => v (f l)) ⟨k,mem_univ _⟩
  have h0 : v (f i) ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero hk) (hm k (mem_univ _)))
  by_contra! hn
  have hh : v (∑ i, f i) = v (f i) := by
    apply v.map_sum_eq_of_lt hi
    intro j hj
    have hne : i ≠ j := Ne.symm (notMem_singleton.mp (mem_sdiff.mp hj).2)
    refine lt_of_le_of_ne (hm j (mem_univ _)) ?_
    intro he
    obtain ⟨l,hl⟩ := hn i j hne h0 he.symm
    exact (not_lt_of_ge (hm l (mem_univ _))) hl
  rw [hs,map_zero] at hh
  exact h0 hh.symm

theorem valuedIndependent (v : Valuation F Γ)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1)
    (z : κ → F) (hz : ∀ i, v (z i) ≠ 0)
    (hi : Function.Injective (fun i => v (z i))) :
    LinearIndependent K z := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  by_contra hn
  have hval (i : κ) (hi' : g i ≠ 0) : v (g i • z i) = v (z i) := by
    rw [Algebra.smul_def, map_mul, hv _ hi', one_mul]
  obtain ⟨i,j,hne,h0,he,_⟩ := tied v (fun i => g i • z i) hg ⟨k,by rw [hval _ hn]; exact hz k⟩
  have ha : g i ≠ 0 := by intro h'; simp [h'] at h0
  have hb : g j ≠ 0 := by intro h'; apply h0; simpa [h'] using he
  rw [hval _ ha,hval _ hb] at he
  exact hne (hi he)

theorem radix {Q a b c d : ℕ} (hb : b < Q) (hd : d < Q)
    (he : Q*a+b = Q*c+d) : a = c ∧ b = d := by
  have ht := congrArg (fun x => x % Q) he
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd] at ht
  have hq : 0 < Q := Nat.zero_lt_of_lt hb
  have hh := congrArg (fun x => x / Q) he
  simp only [Nat.mul_add_div hq,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hd,Nat.add_zero] at hh
  exact ⟨hh,ht⟩

theorem blockIndependent (v : Valuation F Γ)
    (hv : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1)
    (x y : ι → F) (Q : ℕ) (hx : ∀ i, v (x i) ≠ 0)
    (hi : Function.Injective (fun e : ι → ℕ => ∏ i, (v (x i))^(e i)))
    (hy : ∀ i, v (y i) = (v (x i))^Q)
    (a b : κ → ι → ℕ) (hb : ∀ j i, b j i < Q)
    (hab : ∀ j k, a j = a k → b j = b k → j = k) :
    LinearIndependent K (fun j => ∏ i, x i ^ b j i * y i ^ a j i) := by
  have he (j : κ) : v (∏ i, x i ^ b j i * y i ^ a j i) =
      ∏ i, v (x i) ^ (Q * a j i + b j i) := by
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_mul,map_pow,map_pow,hy,pow_add,pow_mul,mul_comm]
  apply valuedIndependent v hv
  · intro j
    rw [he]
    exact prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))
  intro j k h
  simp only [he] at h
  have h' : (fun i => Q*a j i + b j i) = (fun i => Q*a k i + b k i) := hi h
  have h'' (i : ι) := radix (hb j i) (hb k i) (congrFun h' i)
  exact hab j k (funext fun i => (h'' i).1) (funext fun i => (h'' i).2)

theorem equalRatio (v : Valuation F Γ) (u w : F)
    (hn : v u ≠ 0) (he : v u = v w) : v (u/w) = 1 := by
  rw [v.map_div,← he,div_self hn]

theorem smallCorrection (v : Valuation F Γ) (x : F)
    (w : ι → F) (h : ∀ i, v (w i) = 1) (Q : ℕ) (a : ι → ℤ) :
    v (x^Q / ∏ i, w i ^ a i) = (v x)^Q := by
  simp [v.map_div,map_prod,map_zpow₀,h]

theorem rounding {α : Type*} [Fintype α] (A u : α → ℝ) (L : ℝ)
    (ha : ∀ i, |A i| ≤ L) :
    |(∑ i, A i * u i) - ∑ i, A i * (⌊u i⌋ : ℝ)| ≤ Fintype.card α * L := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (i : α) : |A i * u i - A i * (⌊u i⌋ : ℝ)| ≤ L := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [Int.lt_floor_add_one (u i)])).trans (ha i)
  simpa using sum_le_sum (s := univ) (fun i _ => hh i)

omit [Fintype ι] in
theorem oneDirection (a b : ι → ℝ) (ha : ∀ i, a i ≠ b i)
    (w : ι → ℝ) (hw : ∀ i, a i * w i = b i * w i) : w = 0 := by
  funext i
  have h : (a i-b i)*w i = 0 := by rw [sub_mul,hw i,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (ha i))

theorem switched :
    (∃ w : ℝ × ℝ, w ≠ 0 ∧ w.1 = 0) ∧ (∃ w : ℝ × ℝ, w ≠ 0 ∧ w.2 = 0) ∧
    ¬ (∃ w : ℝ × ℝ, w ≠ 0 ∧ w.1 = 0 ∧ w.2 = 0) := by
  refine ⟨⟨(0,1), by simp, rfl⟩,⟨(1,0), by simp, rfl⟩, ?_⟩
  rintro ⟨w,hw,h1,h2⟩
  exact hw (Prod.ext h1 h2)

theorem coefficientBoundary (v : Valuation F Γ) (p : F)
    (hp : v p ≠ 0) (hs : v p < 1) : 1 < v (p/p^2) := by
  rw [v.map_div, map_pow, lt_div_iff₀ (pow_pos (pos_of_ne_zero hp) _), one_mul, pow_two]
  simpa using mul_lt_mul_of_pos_left hs (pos_of_ne_zero hp)

end TiedWeights
#print axioms TiedWeights.tied
#print axioms TiedWeights.valuedIndependent
#print axioms TiedWeights.radix
#print axioms TiedWeights.blockIndependent
#print axioms TiedWeights.equalRatio
#print axioms TiedWeights.smallCorrection
#print axioms TiedWeights.rounding
#print axioms TiedWeights.oneDirection
#print axioms TiedWeights.switched
#print axioms TiedWeights.coefficientBoundary
