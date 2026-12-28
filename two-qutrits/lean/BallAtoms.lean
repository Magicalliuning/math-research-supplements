import Products
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

theorem seven_sum {w : ℂ} (hw : IsPrimitiveRoot w 7) {r s : ℕ} (hr : r < 7) (hs : s < 7) :
    (∑ k ∈ Finset.range 7, ((w^k)^r * star ((w^k)^s))) =
    if r=s then (7:ℂ) else 0 := by
  have z : w ≠ 0 := hw.ne_zero (by decide)
  have p : star (w^s) = (w^s)⁻¹ := by
    rw [Complex.star_def,← Complex.inv_eq_conj (by rw [norm_pow,hw.norm'_eq_one (by decide),one_pow])]
  have h (k : ℕ) :
      (w^k)^r * star ((w^k)^s) = (w^r * (w^s)⁻¹)^k := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm k r,Nat.mul_comm k s,pow_mul,pow_mul,star_pow,p,mul_pow]
  simp only [h]
  by_cases he : r=s
  · subst s
    simp [mul_inv_cancel₀ (pow_ne_zero r z)]
  rw [if_neg he]
  have hn : w^r * (w^s)⁻¹ ≠ 1 :=
    fun e => he (hw.pow_inj hr hs ((mul_inv_eq_one₀ (pow_ne_zero _ z)).mp e))
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [geom_sum_mul,zero_mul,mul_pow,inv_pow,← pow_mul,← pow_mul,
    Nat.mul_comm r,Nat.mul_comm s,pow_mul,pow_mul,hw.pow_eq_one,one_pow,one_pow,
    inv_one,one_mul,sub_self]


/-- A Sidon set of three exponents modulo seven. -/
def exponent (i : I3) : ℕ := if i=0 then 0 else if i=1 then 1 else 3
def label (p : Idx) : ℕ := exponent p.1 + exponent p.2
theorem label_bound : ∀ p : Idx, label p < 7 := by decide +kernel
theorem label_test : ∀ p q : Idx, label p=label q ↔ p=q ∨ p.swap=q := by decide +kernel

/-- Real symmetric data for a matrix supported on the diagonal and swap. -/
def triples (a b c h k l : ℝ) : I3 → I3 → ℝ :=
  fun i j => if i=0 then (if j=0 then a else if j=1 then h else k)
    else if i=1 then (if j=0 then h else if j=1 then b else l)
    else if j=0 then k else if j=1 then l else c
def block (a b c h k l u w f : ℝ) : Op := of fun p q =>
    (if p.swap=q then ((triples a b c h k l p.1 p.2):ℂ) else 0) +
    (if p=q then ((triples 0 0 0 u w f p.1 p.2):ℂ) else 0)

theorem index3 (u : I3) : u=0 ∨ u=1 ∨ u=2 := by fin_cases u <;> decide

def left (x : ℝ) := √|x|
def right (x : ℝ) := if 0 ≤ x then left x else -left x

theorem axes (x : ℝ) :
    left x ^ 2 = |x| ∧ right x ^ 2 = |x| ∧ left x * right x = x := by
  have h : left x ^ 2 = |x| := Real.sq_sqrt (abs_nonneg _)
  refine ⟨h,?_⟩
  unfold right
  split
  · exact ⟨h,by rw [← sq,h,abs_of_nonneg (by assumption)]⟩
  · exact ⟨by simpa using h,by rw [mul_neg,← sq,h,abs_of_neg (by linarith),neg_neg]⟩

def spin (v : I3 → ℝ) (z : ℂ) : Col := fun i => z ^ exponent i * (v i:ℂ)
def amp (v : I3 → ℝ) (p : Idx) : ℝ := left (v p.1)*right (v p.2)
def mean (v : I3 → ℝ) : Op := of fun p q =>
  if label p=label q then ((amp v p*amp v q:ℝ):ℂ) else 0

theorem mean_sep (v : I3 → ℝ) : Sep (mean v) := by
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / 7)
  have hz : IsPrimitiveRoot z 7 := by
    simpa only [z,Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 7 (by decide)
  let X := fun n : ℕ => spin (left ∘ v) (z^n)
  let Y := fun n : ℕ => spin (right ∘ v) (z^n)
  have e (p : Idx) (n : ℕ) :
      tensorCol (X n) (Y n) p = (z^n)^label p * (amp v p : ℂ) := by
    simp only [X,Y,tensorCol,spin,Function.comp_apply,amp,label,pow_add,Complex.ofReal_mul]
    ring
  suffices mean v = (1/7:ℝ) • (∑ n ∈ Finset.range 7, ket (X n) ⊗ₖ ket (Y n)) by
    rw [this]
    exact Sep.scale (by norm_num) (Cube.sep_sum _ _ fun n _ => Sep.product (ket_pos _) (ket_pos _))
  ext p q
  simp only [Matrix.smul_apply,Matrix.sum_apply,← kprod]
  simp only [ket,vecMulVec_apply,Pi.star_apply,e,
    Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal,mean,of_apply]
  have aux (n : ℕ) :
      (z^n)^label p*(amp v p:ℂ)*((amp v q:ℂ)*star ((z^n)^label q)) =
      (amp v p:ℂ)*(amp v q:ℂ)*((z^n)^label p*star ((z^n)^label q)) := by ring
  simp_rw [← Complex.star_def,aux]
  rw [← Finset.mul_sum,seven_sum hz (label_bound p) (label_bound q)]
  split <;> push_cast <;> ring

theorem amp_diag (v : I3 → ℝ) (i j : I3) :
    amp v (i,j) * amp v (i,j)=|v i * v j| := by
  rw [← sq,amp,mul_pow,(axes (v i)).1,(axes (v j)).2.1,abs_mul]
theorem amp_swap (v : I3 → ℝ) (i j : I3) :
    amp v (i,j) * amp v (j,i)=v i * v j := by
  unfold amp
  calc
    _ = (left (v i) * right (v i)) * (left (v j) * right (v j)) := by ring
    _ = _ := by rw [(axes (v i)).2.2,(axes (v j)).2.2]

theorem mean_formula (v : I3 → ℝ) :
    mean v = block (v 0^2) (v 1^2) (v 2^2) (v 0*v 1) (v 0*v 2) (v 1*v 2)
      |v 0*v 1| |v 0*v 2| |v 1*v 2| := by
  have e (i j : I3) : triples (v 0^2) (v 1^2) (v 2^2) (v 0*v 1) (v 0*v 2) (v 1*v 2) i j =
      v i * v j := by
    rcases index3 i with rfl|rfl|rfl <;> rcases index3 j with rfl|rfl|rfl <;>
      simp [triples,pow_two,mul_comm,indices]
  have f (i j : I3) : triples 0 0 0 |v 0*v 1| |v 0*v 2| |v 1*v 2| i j =
      (if i=j then 0 else |v i*v j|) := by
    rcases index3 i with rfl|rfl|rfl <;> rcases index3 j with rfl|rfl|rfl <;>
      norm_num [triples,mul_comm,indices]
  ext ⟨i,j⟩ q
  simp only [mean,block,of_apply,e,f,label_test,Prod.swap_prod_mk]
  by_cases hp : (i,j)=q
  · subst q
    by_cases he : i=j
    · subst j; simp [amp_swap]
    · simp [he,Ne.symm he,amp_diag]
  · by_cases hk : (j,i)=q
    · subst q; simp [hp,amp_swap]
    · simp [hp,hk]

theorem column_sep (x y z : ℝ) :
    Sep (block (x^2) (y^2) (z^2) (x*y) (x*z) (y*z) |x*y| |x*z| |y*z|) := by
  have e := mean_sep ![x,y,z]
  rw [mean_formula] at e
  exact e

end
end Wave.Contact
#print axioms Wave.Contact.seven_sum
#print axioms Wave.Contact.mean_sep
#print axioms Wave.Contact.column_sep

