import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace FlipBudget
-- Real-variable polynomial bounds for all long paths, without angle grids.
theorem derivativeSq (x : ℝ) (hx : 0 ≤ x) :
    x^6*(1-x) ≤ 1/16 := by
  have h : 0 ≤ (7*x-6)^2 * (16807*x^5 + 12005*x^4 + 8232*x^3 +
      5292*x^2 + 3024*x + 1296) := by positivity
  linarith only [h]

def good (j d n : ℚ) : Prop :=
    0 < n ∧ 0 < 1-d ∧ 0 ≤ j ∧ (1-d)^2+j^2 ≤ n^2 ∧
    n*(27/64)+n*j/(2*(n+1-d)) - d ≤ 27/64 ∧
    n+n*j/(2*(n+1-d)) - d ≤ 1
instance (j d n : ℚ) : Decidable (good j d n) := by unfold good; infer_instance

theorem rows :
    good (2/10) (47/1000) (974/1000) ∧
    good (4/10) (108/1000) (978/1000) ∧
    good (6/10) (188/1000) (101/100) := by decide +kernel

theorem longPath {K n a j c d α : ℝ}
    (hk : 0 < K) (hkn : K ≤ n) (ha : 0 < a) (hj : 0 ≤ j)
    (hα : α*(K+a) ≤ 2*j)
    (hc : 27/64 ≤ c) (h1 : c ≤ 1)
    (hlo : n*(27/64)+n*j/(2*(n+a)) - d ≤ 27/64)
    (hhi : n+n*j/(2*(n+a)) - d ≤ 1) :
    K*(c+α/4) - d ≤ c := by
  have hn := hk.trans_le hkn
  have hα' : K*α/4 ≤ n*j/(2*(n+a)) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*(n+a))]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K+a)
    linarith only [mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ K*(n+a)),
      mul_le_mul_of_nonneg_left hkn (by positivity : 0 ≤ a*j)]
  have hcc : 0 ≤ c := by linarith
  rcases le_total n 1 with h|h
  · linarith only [hα',hlo,mul_le_mul_of_nonneg_right hkn hcc,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hc)]
  · linarith only [hα',hhi,mul_le_mul_of_nonneg_right hkn hcc,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)]

-- Volume fraction d, integral J divided by full volume, three endpoint scores f.
theorem oneCone {d J f₁ f₂ f₃ g₁ g₂ g₃ c : ℝ} (hd : 0 ≤ d)
    (hJ : 4*J ≤ d*(f₁+f₂+f₃-1))
    (h₁ : f₁ ≤ g₁+c+1/50) (h₂ : f₂ ≤ g₂+c+1/50)
    (h₃ : f₃ ≤ g₃+c+1/50) :
    (94/100-3*c)*d + 4*J ≤ (g₁+g₂+g₃)*d := by
  linarith only [hJ, mul_le_mul_of_nonneg_left h₁ hd, mul_le_mul_of_nonneg_left h₂ hd,
    mul_le_mul_of_nonneg_left h₃ hd]

-- An edge row integrated over the full angular sector.
theorem dualRow {price J d c cost : ℝ}
    (hcover : (4*(69/100)+3*c)*d - 4*J ≤ price)
    (hcost : (94/100-3*c)*d + 4*J ≤ cost*d) :
    -price + (37/10)*d ≤ cost*d := by linarith

theorem dualTotal {c E a b δ : ℝ}
    (h : a+b+c+δ ≤ 94/100+4*E) :
    (37/10) - (4*(69/100-E)+3*c) ≥ (a-b)+2*(b-c)+δ := by linarith

-- Fractional packing. The bound on omitted F is proved by integration in the note.
theorem pack {I : Type} [Fintype I] (y d J cost : I → ℝ) (a b c δ E ε : ℝ)
    (hy : ∀ i, 0 ≤ y i)
    (hrow : ∀ i, (94/100-3*c)*d i + 4*J i ≤ cost i*d i)
    (hmiss : E - (∑ i, y i*J i) + ε ≤ 69/100*(1-∑ i, y i*d i))
    (hpaths : a+b+c+δ ≤ 94/100+4*E) :
    (a-b)+2*(b-c)+δ+4*ε+3*c*(1-∑ i,y i*d i) ≤
      (∑ i, y i*(cost i*d i)) + 37/10*(1-∑ i,y i*d i) := by
  have h : (94/100-3*c)*(∑ i,y i*d i)+4*(∑ i,y i*J i)
      ≤ ∑ i,y i*(cost i*d i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    linarith only [mul_le_mul_of_nonneg_left (hrow i) (hy i)]
  linarith only [h, hmiss, hpaths]

theorem routed {u v A B d δ : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : A ≤ 1) (hB : B ≤ 2)
    (hp : u+2*v+δ ≤ u*A+v*B+37/10*d) : δ ≤ 37/10*d := by
  linarith only [hp, mul_le_mul_of_nonneg_left hA hu, mul_le_mul_of_nonneg_left hB hv]

theorem uniform {d δ : ℝ} (hp : δ < 37/10*d) (hd : 1/10000 ≤ δ) :
    1/37000 < d := by linarith

theorem ordinary {d : ℝ} (hp : (12:ℝ)/1000 < 37/10*d) :
    3/925 < d := by linarith

theorem positiveGap {d δ ε : ℝ} (hδ : 0 < δ) (he : 0 ≤ ε)
    (hin : 0 < d → 0 < ε) (hp : δ+4*ε ≤ 37/10*d) :
    δ < 37/10*d := by
  have hd' : 0 < d := by linarith
  linarith [hin hd']

def vol6 (u v w : ℝ × ℝ × ℝ) : ℝ :=
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1) -
  u.2.1*(v.1*w.2.2-v.2.2*w.1) +
  u.2.2*(v.1*w.2.1-v.2.1*w.1)

theorem flipDet (a b c d : ℝ × ℝ × ℝ) :
    vol6 a b c + vol6 a c d - (vol6 a b d + vol6 b c d)
      = -vol6 (b-a) (c-a) (d-a) := by
  simp only [vol6, Prod.fst_sub, Prod.snd_sub]
  ring

-- Difference of normalized volumes when exactly two triangles flip.
theorem hinge {m p q L u v : ℝ}
    (hfull : m + max p q = 1)
    (hp : L ≤ u + 37/10*(1-(m+p)))
    (hq : L ≤ v + 37/10*(1-(m+q))) :
    (p < q ∧ L ≤ u+37/10*(q-p) ∧ L ≤ v) ∨
    (p = q ∧ L ≤ u ∧ L ≤ v) ∨
    (q < p ∧ L ≤ u ∧ L ≤ v+37/10*(p-q)) := by
  rcases lt_trichotomy p q with h|h|h
  · rw [max_eq_right h.le] at hfull
    exact .inl ⟨h,by linarith,by linarith⟩
  · rw [h,max_self] at hfull
    exact .inr (.inl ⟨h,by linarith,by linarith⟩)
  · rw [max_eq_left h.le] at hfull
    exact .inr (.inr ⟨h,by linarith,by linarith⟩)

#print axioms derivativeSq
#print axioms rows
#print axioms longPath
#print axioms oneCone
#print axioms dualRow
#print axioms dualTotal
#print axioms pack
#print axioms routed
#print axioms uniform
#print axioms ordinary
#print axioms positiveGap
#print axioms flipDet
#print axioms hinge
end FlipBudget
