import TriIntegral

/-! The three faces obtained by merging adjacent coordinates of a uniform
tetrahedron have densities 3u, 3v and 3w. The proof uses only two uses of
Fubini on triangles and works for continuous signed test functions. -/
noncomputable section
open MeasureTheory Set
namespace SquareFan

def second (f : Func3) : Func3 := fun t d b => ∫ r in (0:ℝ)..t, f (t-r) (d+b) r
def third (f : Func3) : Func3 := fun t d b => ∫ r in (0:ℝ)..t, f r b (t-r+d)
variable {f : Func3}

lemma reg_second (hf : Reg3 f) : Reg3 (second f) :=
  continuous_segment (X := ℝ × ℝ × ℝ)
    (fun p r => f (p.1-r) (p.2.1+p.2.2) r)
    (hf.comp (show Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      (z.1.1-z.2,z.1.2.1+z.1.2.2,z.2)) by fun_prop)) _ continuous_fst

lemma reg_third (hf : Reg3 f) : Reg3 (third f) :=
  continuous_segment (X := ℝ × ℝ × ℝ)
    (fun p r => f r p.2.2 (p.1-r+p.2.1))
    (hf.comp (show Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      (z.2,z.1.2.2,z.1.1-z.2+z.1.2.1)) by fun_prop)) _ continuous_fst

lemma second_density (hf : Reg3 f) :
    tri (second f) = tri (fun u v w => v*f u v w) := by
  let L := fun t : ℝ => ∫ r in (0:ℝ)..t, f (t-r) (1-t) r
  have hL : Continuous L := continuous_segment (fun t r => f (t-r) (1-t) r)
    (hf.comp (show Continuous (fun p : ℝ × ℝ => (p.1-p.2,1-p.1,p.2)) by fun_prop))
      _ continuous_id
  have hs := swap_lower (r := 1) (by norm_num) (fun _ t => L t) (hL.comp continuous_snd)
  have h := tri_cycle (f := fun u v w => v*f u v w) ((continuous_fst.comp continuous_snd).mul hf)
  rw [← h]
  unfold tri second
  simp_rw [show ∀ s t : ℝ, s-t+(1-s)=1-t from fun _ _ => by ring]
  rw [hs]
  simp only [intervalIntegral.integral_const,smul_eq_mul,L,intervalIntegral.integral_const_mul]

lemma third_density (hf : Reg3 f) :
    tri (third f) = tri (fun u v w => w*f u v w) := by
  have h := tri_back (f := fun u v w => w*f u v w)
    ((continuous_snd.comp continuous_snd).mul hf)
  rw [← h]
  unfold tri third
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
  simp_rw [show ∀ t r : ℝ, t-r+(s-t)=s-r from fun _ _ => by ring]
  rw [swap_lower hs.1 (fun _ r => f r (1-s) (s-r))
    (hf.comp (show Continuous (fun p : ℝ × ℝ => (p.2,1-s,s-p.2)) by fun_prop))]
  simp only [intervalIntegral.integral_const,smul_eq_mul]

theorem merge_density (hf : Reg3 f) :
    tri (fun t d b => t*f t d b + second f t d b + third f t d b) = tri f := by
  have ha : Reg3 (fun u v w => u*f u v w) := continuous_fst.mul hf
  have hb : Reg3 (fun u v w => v*f u v w) := (continuous_fst.comp continuous_snd).mul hf
  have hc : Reg3 (fun u v w => w*f u v w) := (continuous_snd.comp continuous_snd).mul hf
  rw [tri_add (f := fun t d b => t*f t d b + second f t d b)
      (ha.add (reg_second hf)) (reg_third hf),
    tri_add ha (reg_second hf),second_density hf,third_density hf,
    ← tri_add ha hb,← tri_add (f := fun u v w => u*f u v w + v*f u v w) (ha.add hb) hc]
  apply tri_congr
  intro u v w _ _ _ hs
  rw [← add_mul,← add_mul,hs,one_mul]

theorem tetra_bound (hf : Reg3 f) (m : ℝ)
    (h : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a+b+c+d=1 →
       3*m ≤ f (a+c) d b + f c (b+d) a + f a b (c+d)) :
    m ≤ tri f := by
  have ht : Reg3 (fun t _ _ => t*(3*m)) := continuous_fst.mul continuous_const
  have hm : tri (fun t _ _ => t*(3*m)) = m := by
    have hx : tri (fun t _ _ => t*(3*m)) = tri (fun _ d _ => d*(3*m)) :=
      (tri_swap (fun t _ _ => t*(3*m))).symm
    have hy : tri (fun t _ _ => t*(3*m)) = tri (fun _ _ b => b*(3*m)) :=
      (tri_inv ht).symm
    have hz : tri (fun t _ _ => t*(3*m)) + tri (fun _ d _ => d*(3*m)) +
        tri (fun _ _ b => b*(3*m)) = 3*m := by
      have hd : Reg3 (fun _ d _ => d*(3*m)) :=
        (continuous_fst.comp continuous_snd).mul continuous_const
      have hb : Reg3 (fun _ _ b => b*(3*m)) :=
        (continuous_snd.comp continuous_snd).mul continuous_const
      rw [← tri_add ht hd,← tri_add (f := fun t d _ => t*(3*m)+d*(3*m)) (ht.add hd) hb]
      refine Eq.trans ?_ (tri_const (3*m))
      apply tri_congr
      intro t d b _ _ _ hs
      rw [← add_mul,← add_mul,hs,one_mul]
    linarith only [hx,hy,hz]
  refine le_trans (le_of_eq hm.symm) ?_
  rw [← merge_density hf]
  apply tri_mono ht (show Reg3 (fun t d b => t*f t d b + second f t d b + third f t d b)
    from ((continuous_fst.mul hf).add (reg_second hf)).add (reg_third hf))
  intro t d b ht' hd hb hs
  have hp : Continuous (fun r : ℝ => f (t-r) (d+b) r) :=
    hf.comp (show Continuous (fun r : ℝ => (t-r,d+b,r)) by fun_prop)
  have hq : Continuous (fun r : ℝ => f r b (t-r+d)) :=
    hf.comp (show Continuous (fun r : ℝ => (r,b,t-r+d)) by fun_prop)
  have hk : Continuous (fun _ : ℝ => f t d b) := continuous_const
  have hu : Continuous (fun _ : ℝ => 3*m) := continuous_const
  have hi := intervalIntegral.integral_mono_on ht'
    (hu.intervalIntegrable (μ := volume) 0 t) (((hk.add hp).add hq).intervalIntegrable _ _)
    (by
      intro r hr
      have hv := h r b (t-r) d hr.1 hb (sub_nonneg.mpr hr.2) hd (by linarith only [hs])
      rw [show r+(t-r)=t by ring,add_comm b d] at hv
      exact hv)
  have hkp : Continuous (fun r : ℝ => f t d b + f (t-r) (d+b) r) := hk.add hp
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add (hkp.intervalIntegrable _ _) (hq.intervalIntegrable _ _),
    intervalIntegral.integral_add (hk.intervalIntegrable _ _) (hp.intervalIntegrable _ _)] at hi
  simpa only [second,third,intervalIntegral.integral_const,smul_eq_mul,sub_zero] using hi

#print axioms merge_density
#print axioms tetra_bound
end SquareFan
