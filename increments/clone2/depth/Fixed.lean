import hankel.Entries
import envelopes.Rates

/-! A fixed lower determinant detects all normalized mixed trials at that depth. -/
noncomputable section
namespace Clone2.Depth
open Matrix Polynomial Set Clone2.Physical Clone2.Duality Clone2.Hankel
open Clone2.Duality.Phase (inverse)
variable {s : ℝ} {m : ℕ}

def safe (s : ℝ) (m : ℕ) := ∀ z ∈ PhysPairs s, 0 ≤ (lower s m z).det

def fee (s : ℝ) (v : Coef m) (x : Pt) :=
  (1-(powVec m (s-x.val) ⬝ᵥ v)^2)*inverse s x

theorem normalized_form (s : ℝ) (v : Coef m) (hv : v 0 = 1) (z : Datum Pt) :
    v ⬝ᵥ (lower s m z *ᵥ v) = z.2 - lin (fee s v) z.1 := by
  have rearrange (a b c : ℝ) : a-b+c = a-(b-c) := by ring
  rw [lower,quadratic,hv,one_pow,mul_one,rearrange]
  simp only [lin,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,←Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => by unfold fee;ring)

theorem safe_test (hs : 2 < s) (h : safe s m) {z : Datum Pt} (hz : z ∈ PhysPairs s)
    (v : Coef m) (hv : v 0 = 1) : lin (fee s v) z.1 ≤ z.2 := by
  classical
  by_contra! hgap
  obtain ⟨y,hy,hp⟩ := cover_finite (rich_pairs s) (Finset.univ.image (nodes m))
  obtain ⟨u,t,hu,ht,hsum,hbad⟩ := dilute (lin (fee s v) z.1) z.2
    (y.2-lin (fee s v) y.1) hgap
  let w := u • z + t • y
  have hw : w ∈ PhysPairs s := physPairs_convex s hz hy hu.le ht.le hsum
  have hneg : v ⬝ᵥ (lower s m w *ᵥ v) < 0 := by
    rw [normalized_form _ _ hv]
    simp only [w,Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst,map_add,
      map_smul,smul_eq_mul]
    linarith only [hbad]
  have hnodes (i : Fin (m+1)) : 0 < w.1 (nodes m i) := by
    have h' := hp _ (Finset.mem_image_of_mem (nodes m) (Finset.mem_univ i))
    simp only [w,Prod.fst_add,Prod.smul_fst,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le (PhysPairs_positive s z hz _))
      (mul_pos ht h')
  have hpos (x : Pt) : 0 < inverse s x := div_pos zero_lt_one
    (sub_pos.mpr (x.property.2.trans_lt hs))
  exact (det_neg (symmetric _ _ _ _) (strict_section (PhysPairs_positive s w hw)
    (fun x => (hpos x).le) s _ _ (nodes_injective m) hnodes
    (fun i => hpos (nodes m i))) hv hneg).not_ge (h w hw)

theorem safe_iff (hs : 2 < s) (m : ℕ) :
    safe s m ↔ ∀ z ∈ PhysPairs s, ∀ v : Coef m, v 0 = 1 → lin (fee s v) z.1 ≤ z.2 := by
  refine ⟨fun h _ hz v hv => safe_test hs h hz v hv,?_⟩
  intro h z hz
  apply accretive
  intro v
  by_cases hv : v 0 = 0
  · exact subspace (PhysPairs_positive s z hz) (w:=inverse s)
      (fun x => div_nonneg zero_le_one (sub_nonneg.mpr (x.property.2.trans hs.le))) s _ _ hv
  let u := (v 0)⁻¹ • v
  have hu : u 0 = 1 := by simp [u,hv]
  have hh : 0 ≤ u ⬝ᵥ (lower s m z *ᵥ u) := by
    rw [normalized_form _ _ hu]
    exact sub_nonneg.mpr (h _ hz _ hu)
  unfold u at hh
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq] at hh
  exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero (inv_ne_zero hv))

theorem poly_vec {p : ℝ[X]} (hd : p.natDegree ≤ m) :
    ∃ v : Coef m, ∀ t : ℝ, powVec m t ⬝ᵥ v = p.eval t := by
  refine ⟨fun i => p.coeff i.val,fun t => ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),←Fin.sum_univ_eq_sum_range]
  simp [dotProduct,powVec,mul_comm]

theorem safe_down (hs : 2 < s) {k : ℕ} (hk : k ≤ m) (h : safe s m) : safe s k := by
  rw [safe_iff hs]
  intro z hz v hv
  let p : ℝ[X] := ∑ i : Fin (k+1), C (v i) * X ^ i.val
  have hd : p.natDegree ≤ m := by
    refine (natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  obtain ⟨u,hu⟩ := poly_vec hd
  have he (t) : powVec m t ⬝ᵥ u = powVec k t ⬝ᵥ v := by
    rw [hu]
    simp only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,dotProduct,powVec]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hu0 := he 0
  rw [zero_eval,zero_eval,hv] at hu0
  have hb := safe_test hs h hz u hu0
  have fee_eq : fee s u = fee s v := by
    funext x
    unfold fee
    rw [he]
  rwa [fee_eq] at hb

end Clone2.Depth
