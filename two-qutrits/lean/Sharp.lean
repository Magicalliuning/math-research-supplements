import APPT
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker
namespace Wave
noncomputable section

def keep (k : ℕ) (p : Idx) : Prop :=
  (p.1 ≠ 2 ∧ p.2 ≠ 2) ∨ (k = 4 ∧ (p.1 ≠ 2 ∨ p.2 ≠ 2)) ∨
  (k = 5 ∧ (p.1 = 0 ∨ p.2 = 0))

def mask (k : ℕ) (p : Idx) : ℂ := by
  classical
  exact if keep k p then 1 else 0

theorem mask_swap (k : ℕ) (p : Idx) : mask k p.swap = mask k p := by
  simp only [mask,keep,Prod.fst_swap,Prod.snd_swap,and_comm,or_comm]
theorem mask_idem (k : ℕ) (p : Idx) : mask k p * mask k p = mask k p := by
  unfold mask
  split <;> simp
theorem mask_star (k : ℕ) (p : Idx) : star (mask k p) = mask k p := by
  unfold mask
  split <;> simp

def sym (k : ℕ) : Op := Matrix.of fun i j =>
  (if i = j then mask k i / 2 else 0) + (if i.swap = j then mask k i / 2 else 0)
def bad (k : ℕ) : Op := 1 - sym k

theorem sym_h (k : ℕ) : (sym k).IsHermitian := by
  ext i j
  change star (sym k j i) = sym k i j
  by_cases h : i = j
  · subst j
    simp [sym,apply_ite star,mask_star]
  by_cases g : i.swap = j
  · subst j
    simp [sym,h,Ne.symm h,mask_star,mask_swap]
  · have h' : j.swap ≠ i := fun e => g (by rw [← e,Prod.swap_swap])
    simp [sym,h,Ne.symm h,g,h']

theorem sym_mult (k : ℕ) (B : Op) (i j : Idx) :
    (sym k * B) i j = (mask k i / 2) * (B i j + B i.swap j) := by
  simp [Matrix.mul_apply,sym,add_mul,Finset.sum_add_distrib,mul_add]
theorem sym_idem (k : ℕ) : sym k * sym k = sym k := by
  ext i j
  rw [sym_mult]
  simp only [sym,of_apply,mask_swap,Prod.swap_swap]
  split_ifs <;> first | ring1 | linear_combination mask_idem k i / 2 | linear_combination mask_idem k i
theorem bad_h (k : ℕ) : (bad k).IsHermitian := isHermitian_one.sub (sym_h k)
theorem bad_idem (k : ℕ) : bad k * bad k = bad k := compl_idem (sym_idem k)

theorem bad_rank {k : ℕ} (hk : k=4 ∨ k=5 ∨ k=6) : (bad k).rank=k := by
  have h := trace_rank (bad_h k) (bad_idem k)
  suffices hx : (bad k).trace = (k:ℂ) by exact_mod_cast h.symm.trans hx
  rcases hk with rfl|rfl|rfl <;>
    norm_num [Matrix.trace,diag_apply,Fintype.sum_prod_type,Fin.sum_univ_three,bad,
      sym,mask,keep,indices]

theorem diag_mass (s : I3 → ℝ) :
    (star (diagv s) ⬝ᵥ diagv s).re = (s 0)^2+(s 1)^2+(s 2)^2 := by
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,diagv,Complex.mul_re]
  ring

theorem quiet (k : ℕ) (t : ℝ) (hs : (rowPT (1+t • bad k)).PosSemidef) (s : I3 → ℝ) :
    0 ≤ (1+t)*((s 0)^2+(s 1)^2+(s 2)^2)-t*score (sym k) s := by
  have he : rowPT (1+t • bad k) = (1+t) • (1 : Op) - t • rowPT (sym k) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [rowPT,of_apply,bad,Matrix.add_apply,Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply,Prod.mk.injEq]
    simp only [eq_comm (a:=c) (b:=a),smul_sub,add_smul,one_smul]
    abel
  have hp := (Complex.nonneg_iff.mp (hs.dotProduct_mulVec_nonneg (diagv s))).1
  rw [he, Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,Matrix.smul_mulVec,
      dotProduct_sub,dotProduct_smul,dotProduct_smul,Complex.sub_re,Complex.real_smul,
      Complex.real_smul,Complex.mul_re,Complex.mul_re,diag_mass,diag_formula] at hp
  simpa using hp

theorem necessary4 {t : ℝ} (ht : 0 ≤ t) (h : (rowPT (1+t • bad 4)).PosSemidef) : t ≤ t4 := by
  have e := quiet 4 t h (fun i => if i=2 then t else 1+t)
  norm_num [score,Fin.sum_univ_three,sym,mask,keep,indices] at e
  apply (bound4 ht).mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 1+t)
  linarith only [e]

theorem necessary5 {t : ℝ} (ht : 0 ≤ t) (h : (rowPT (1+t • bad 5)).PosSemidef) : t ≤ t5 := by
  have e := quiet 5 t h (fun i => if i=0 then 2*(1+t) else if i=1 then t*(1+t) else t)
  norm_num [score,Fin.sum_univ_three,sym,mask,keep,indices] at e
  apply (bound5 ht).mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 1+t)
  linarith only [e]

theorem necessary6 {t : ℝ} (h : (rowPT (1+t • bad 6)).PosSemidef) : t ≤ 2 := by
  have e := quiet 6 t h (fun i => if i=2 then 0 else 1)
  norm_num [score,Fin.sum_univ_three,sym,mask,keep,indices] at e
  linarith only [e]

theorem ppt_iff4 (t : ℝ) (ht : 0 ≤ t) : AllPPT 4 t ↔ t ≤ t4 :=
  ⟨fun h => necessary4 ht (h _ (bad_h 4) (bad_idem 4) (bad_rank (by decide))).2, ppt4 ht⟩
theorem ppt_iff5 (t : ℝ) (ht : 0 ≤ t) : AllPPT 5 t ↔ t ≤ t5 :=
  ⟨fun h => necessary5 ht (h _ (bad_h 5) (bad_idem 5) (bad_rank (by decide))).2, ppt5 ht⟩
theorem ppt_iff6 (t : ℝ) (ht : 0 ≤ t) : AllPPT 6 t ↔ t ≤ 2 :=
  ⟨fun h => necessary6 (h _ (bad_h 6) (bad_idem 6) (bad_rank (by decide))).2, ppt6 ht⟩

end
end Wave
#print axioms Wave.bad_rank
#print axioms Wave.ppt_iff4
#print axioms Wave.ppt_iff5
#print axioms Wave.ppt_iff6

