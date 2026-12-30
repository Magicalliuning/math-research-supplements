import hankel.Forms

/-! A single determinant sign for each degree, with no rank exceptions. -/
noncomputable section
namespace Clone2.Hankel
open Matrix Set Clone2.Physical Clone2.Duality Polynomial
open Clone2.Duality.Phase (inverse)
variable {s : ℝ} {m n : ℕ}

def Common (s : ℝ) (n : ℕ) :=
  ∃ p : ℝ[X], p.natDegree ≤ n+2 ∧ (∀ x ∈ Icc (-2:ℝ) 2, 1/(s-x) ≤ p.eval x) ∧
    ∀ z ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2

theorem rich_pairs (s : ℝ) : rich (PhysPairs s) := by
  refine ⟨⟨_,cycle_law_mem s⟩,physPairs_convex s,PhysPairs_positive s,?_⟩
  exact fun x => ⟨_,phase_flag_mem s x,lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (Phase.occupied x)⟩

theorem normalize (A : Sq m)
    (h : ∀ a : Fin m → ℝ, 0 < headOne a ⬝ᵥ (A *ᵥ headOne a))
    (v : Coef m) (hv : v 0 ≠ 0) : 0 < v ⬝ᵥ (A *ᵥ v) := by
  let a := fun i : Fin m => v i.succ / v 0
  have he : v = v 0 • headOne a := by
    ext i
    cases i using Fin.cases with
    | zero => simp [headOne_zero]
    | succ i =>
      simp only [Pi.smul_apply,smul_eq_mul,headOne,Fin.cons_succ,a,mul_div_cancel₀ _ hv]
  have ht := mul_pos (sq_pos_of_ne_zero hv) (h a)
  conv_rhs => rw [he]
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
  exact ht

theorem positive_det (hs : 2 < s) {z : Datum Pt} (hz : z ∈ PhysPairs s)
    (hn : ∀ i, 0 < z.1 (nodes (n/2) i))
    (h : ∀ a : Fin (n/2) → ℝ, z.2 < lin (fun x : Pt => Normal.polyEval s n a x.val) z.1) :
    0 < (test s n z).det := by
  apply strict_accretive
  intro v hv
  by_cases h0 : v 0 = 0
  · exact strict_section (PhysPairs_positive s z hz) (weight_nonneg hs n) _ _
      _ (nodes_injective _) hn (weight_nodes hs n _) _ h0 hv
  apply normalize _ _ v h0
  intro a
  rw [cost]
  exact sub_pos.mpr (h a)

theorem matching_price {z : Datum Pt} {ν : Law Pt}
    (h : ∀ j : Fin (n+2+1), lin (fun x : Pt => x.val^j.val) ν =
      lin (fun x : Pt => x.val^j.val) z.1)
    (hν : positive ν) {p : ℝ[X]} (hd : p.natDegree ≤ n+2)
    (hp : ∀ x ∈ Icc (-2:ℝ) 2, 1/(s-x) ≤ p.eval x) :
    lin (inverse s) ν ≤ lin (fun x : Pt => p.eval x.val) z.1 := by
  have he := (Normal.matching_moments_iff_lag (by omega : 0 < n+2) ν z.1).mpr h
  obtain ⟨φ,hφ⟩ := Normal.linear_of_poly (by omega : 0 < n+2) hd
  have hf (μ : Law Pt) :
      φ (lin (Normal.lagVec (n+2)) μ) = lin (fun x : Pt => p.eval x.val) μ := by
    simp only [lin,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,hφ]
  rw [←hf,←he]
  exact on_support hν (fun x _ => by rw [hφ];exact hp _ x.property)

theorem obstruction (hs : 2 < s) (hc : s^3-2*s^2-17*s+2=0)
    (hno : ¬Common s n) : ∃ z ∈ PhysPairs s, 0 < (test s n z).det := by
  classical
  have hq := mt (omega2_unrestricted_unification hs hc n).2.2.2.2.2.1.mpr hno
  push Not at hq
  obtain ⟨z,hz,ν,hν,hmatch,hgap⟩ := hq
  let pts := Finset.univ.image (nodes (n/2))
  obtain ⟨y,hy,hpos⟩ := cover_finite (rich_pairs s) pts
  obtain ⟨u,t,hu,ht,hsum,hbad⟩ := dilute (lin (inverse s) ν) z.2
    (y.2-lin (inverse s) y.1) hgap
  have hmix := physPairs_convex s hz hy hu.le ht.le hsum
  refine ⟨_,hmix,positive_det hs hmix ?_ ?_⟩
  · intro i
    have ha := hpos (nodes (n/2) i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [Prod.fst_add,Prod.smul_fst,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le (PhysPairs_positive s z hz _)) (mul_pos ht ha)
  · intro a
    obtain ⟨p,hd,hp,he,_⟩ := Normal.realize_polyEval_x hs hc n a
    have hz' := matching_price (n:=n) (z:=z) hmatch hν hd hp
    have hy' : lin (inverse s) y.1 ≤ lin (fun x : Pt => p.eval x.val) y.1 := by
      simp only [lin,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (hp x.val x.property) (PhysPairs_positive s y hy x))
    have he' : (fun x : Pt => Normal.polyEval s n a x.val) = fun x : Pt => p.eval x.val :=
      funext fun x => (he x.val x.property).symm
    rw [he']
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_snd,Prod.smul_fst,map_add,map_smul,smul_eq_mul]
    linarith only [hbad,mul_le_mul_of_nonneg_left hz' hu.le,mul_le_mul_of_nonneg_left hy' ht.le]

theorem criterion (hs : 2 < s) (hc : s^3-2*s^2-17*s+2=0) (n : ℕ) :
    Common s n ↔ ∀ z ∈ PhysPairs s, (test s n z).det ≤ 0 := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := (omega2_unrestricted_unification hs hc n).2.2.2.1.mp h
    intro z hz
    have hq : headOne a ⬝ᵥ (test s n z *ᵥ headOne a) ≤ 0 := by
      rw [cost]
      exact sub_nonpos.mpr (ha z hz)
    exact det_nonpos (symmetric _ _ _ _) (subspace (PhysPairs_positive s z hz)
      (weight_nonneg hs n) s _) (headOne_zero a) hq
  · intro h
    by_contra hno
    obtain ⟨z,hz,hp⟩ := obstruction (n:=n) hs hc hno
    exact hp.not_ge (h z hz)

theorem close (hs : 2 < s) (hc : s^3-2*s^2-17*s+2=0) (n : ℕ)
    (h : ∀ z ∈ PhysPairs s, (test s n z).det ≤ 0) : omega2 = (4+s)/16 :=
  (omega2_unrestricted_unification hs hc n).2.1 ((criterion hs hc n).mpr h)

end Clone2.Hankel
