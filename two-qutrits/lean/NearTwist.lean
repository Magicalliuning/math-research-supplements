import NearTests
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

def diagC (H : Op) : Mat := of fun i j => H (i,i) (j,j)
def cost (H : Op) (i j : I3) : ℝ := if i=j then 0 else (H (i,j) (i,j)).re
def qform (A : Mat) (x : Col) := (star x ⬝ᵥ A *ᵥ x).re
def diagSum (H : Op) (x y : Col) :=
  qform (diagC H) (x*y) + ∑ i, ∑ j, cost H i j * ‖x i‖^2 * ‖y j‖^2

def freq (p : Idx) : ℕ := exponent p.1 + (3-exponent p.2)
def wing (z : ℂ) (x : Col) : Col := fun i => z ^ exponent i * x i
def wing' (z : ℂ) (x : Col) : Col := fun i => z ^ (3-exponent i) * x i
def phase := Complex.exp (2 * Real.pi * Complex.I / 7)
theorem root : IsPrimitiveRoot phase 7 := by
  simpa [phase] using Complex.isPrimitiveRoot_exp 7 (by decide)
theorem freq_bound : ∀ p : Idx, freq p < 7 := by decide +kernel
theorem match_freq : ∀ p q : Idx, freq p=freq q ↔ (p.1=p.2 ∧ q.1=q.2) ∨ p=q := by
  decide +kernel

theorem align_wing (a : Shape) (x y : Col) (z : ℂ) :
    align a (wing z x) (wing' z y) = z^3 * align a x y := by
  rw [align,align,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases index3 i with rfl|rfl|rfl <;> norm_num [wing,wing',exponent,indices] <;> ring

theorem term (H : Op) (x y : Col) (p q : Idx) :
    (∑ k ∈ Finset.range 7,
      star (tensorCol (wing (phase^k) x) (wing' (phase^k) y) p) *
        (H p q * tensorCol (wing (phase^k) x) (wing' (phase^k) y) q)) =
     (7:ℂ) * (if freq p=freq q then star (tensorCol x y p)*(H p q * tensorCol x y q) else 0) := by
  have h (w : ℂ) (p : Idx) :
      tensorCol (wing w x) (wing' w y) p=w^freq p*tensorCol x y p := by
    simp only [tensorCol,wing,wing',freq,pow_add]; ring
  have ht (k : ℕ) : star ((phase^k)^freq p*tensorCol x y p) *
        (H p q*((phase^k)^freq q*tensorCol x y q)) =
        ((phase^k)^freq q*star ((phase^k)^freq p)) *
         (star (tensorCol x y p)*(H p q*tensorCol x y q)) := by rw [star_mul]; ring
  simp only [h,ht,← Finset.sum_mul]
  rw [seven_sum root (freq_bound q) (freq_bound p)]
  by_cases he : freq p=freq q
  · simp [he]
  · simp [he,Ne.symm he]

theorem group_freq (H : Op) (x y : Col) :
    (∑ p, ∑ q, if freq p=freq q then star (tensorCol x y p)*(H p q*tensorCol x y q) else 0).re =
      diagSum H x y := by
  let T := fun p q => star (tensorCol x y p)*(H p q*tensorCol x y q)
  have e (i j : I3) :
      (∑ q, if freq (i,j)=freq q then T (i,j) q else 0) =
      (if i=j then ∑ k, T (i,i) (k,k) else 0) +
      (if i=j then 0 else T (i,j) (i,j)) := by
    by_cases he : i=j
    · subst j
      have heq (q : Idx) : freq (i,i)=freq q ↔ q.1=q.2 := by
        rw [match_freq]
        simp only [true_and]
        exact or_iff_left_of_imp (fun h => by subst q; rfl)
      simp [heq,Fintype.sum_prod_type]
    · simp [match_freq,he]
  have g (i j : I3) :
      (if i=j then (0:ℂ) else T (i,j) (i,j)).re = cost H i j * ‖x i‖^2 * ‖y j‖^2 := by
    by_cases he : i=j
    · simp [cost,he]
    rw [if_neg he,cost,if_neg he]
    have hr : T (i,j) (i,j)=
        (H (i,j) (i,j))*((x i)*star (x i))*((y j)*star (y j)) := by
      simp only [T,tensorCol,star_mul]
      ring
    rw [hr,Complex.star_def,Complex.mul_conj,Complex.mul_conj,
      Complex.mul_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.normSq_eq_norm_sq]
  change (∑ p, ∑ q, if freq p=freq q then T p q else 0).re = _
  rw [Fintype.sum_prod_type]
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,Complex.add_re]
  rw [diagSum]
  congr 1
  · simp [qform,Matrix.mulVec,dotProduct,diagC,T,tensorCol,Finset.mul_sum]
  · simp only [Complex.re_sum,g]

theorem phase_average (H : Op) (x y : Col) :
    ∑ k ∈ Finset.range 7, prod H (wing (phase^k) x) (wing' (phase^k) y) =
      7 * diagSum H x y := by
  simp only [prod,← Complex.re_sum,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s:=Finset.range 7) (t:=Finset.univ (α:=Idx)),term]
  simp only [← Finset.mul_sum]
  rw [Complex.mul_re,group_freq]
  norm_num

theorem Restricted.twist {a : Shape} {H : Op} (h : Restricted a H)
    {x y : Col} (he : align a x y=0) :
    0 ≤ prod H x y ∧ prod H x y ≤ 7 * diagSum H x y := by
  refine ⟨h _ _ he,?_⟩
  rw [← phase_average]
  have hn (k : ℕ) : 0 ≤ prod H (wing (phase^k) x) (wing' (phase^k) y) :=
    h _ _ (by rw [align_wing,he,mul_zero])
  have hh := Finset.single_le_sum (s:=Finset.range 7) (fun k _ => hn k)
    (show (0:ℕ)∈Finset.range 7 by decide)
  have u : wing 1 x=x := by funext i; simp [wing]
  have v : wing' 1 y=y := by funext i; simp [wing']
  simpa only [pow_zero,u,v] using hh

theorem Restricted.averaged {a : Shape} {H : Op} (h : Restricted a H)
    {x y : Col} (he : align a x y=0) : 0 ≤ diagSum H x y := by
  obtain ⟨u,w⟩ := h.twist he
  linarith

end
end Wave.Near
#print axioms Wave.Near.match_freq
#print axioms Wave.Near.phase_average
#print axioms Wave.Near.Restricted.twist

