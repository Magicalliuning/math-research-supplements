import Original
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral

/- A scalar test can be normalized by an affine minorant. At most d+2
points are needed for arbitrarily small average slack, with the prescribed
barycentre exactly. -/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

section Hull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {m : ℕ}

theorem finite_hull (hm : Module.finrank ℝ E + 1 ≤ m) (hs : s.Nonempty) {x : E}
    (hx : x ∈ convexHull ℝ s) :
    ∃ (z : Fin m → E) (w : Fin m → ℝ), (∀ i, z i ∈ s) ∧ w ∈ stdSimplex ℝ (Fin m) ∧
      ∑ i, w i • z i = x := by
  classical
  obtain ⟨I,hI,y,v,hy,hi,hv,h1,h2⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card I ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hi.card_le_finrank_succ.trans
      ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans hm)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let z := Function.extend e y (fun _ => hs.some)
  let w := Function.extend e v (fun _ => (0:ℝ))
  have h0 (i) (h : i ∉ range e) : w i = 0 := Function.extend_apply' _ _ _ h
  have hw (j) : w (e j) = v j := e.injective.extend_apply _ _ j
  have hz (j) : z (e j) = y j := e.injective.extend_apply _ _ j
  refine ⟨z,w,?_,⟨?_,?_⟩,?_⟩
  · intro i
    by_cases h : i ∈ range e
    · obtain ⟨j,rfl⟩ := h
      rw [hz]
      exact hy (mem_range_self _)
    · rw [show z i = hs.some from Function.extend_apply' _ _ _ h]
      exact hs.some_mem
  · intro i
    by_cases h : i ∈ range e
    · obtain ⟨j,rfl⟩ := h
      rw [hw]
      exact (hv j).le
    · exact (h0 i h).ge
  · exact (Fintype.sum_of_injective e e.injective v w h0 fun i => (hw i).symm).symm.trans h1
  · refine Eq.trans ?_ h2
    exact (Fintype.sum_of_injective e e.injective (fun i => v i • y i) (fun j => w j • z j)
      (fun i h => by rw [h0 i h,zero_smul]) (fun j => by rw [hw,hz])).symm

lemma compact_hull (hs : IsCompact s) (hne : s.Nonempty) : IsCompact (convexHull ℝ s) := by
  let m := Module.finrank ℝ E + 1
  let D := {z : Fin m → E | ∀ i, z i ∈ s} ×ˢ stdSimplex ℝ (Fin m)
  let F (p : (Fin m → E) × (Fin m → ℝ)) := ∑ i, p.2 i • p.1 i
  have he : convexHull ℝ s = F '' D := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,w,hz,hw,h⟩ := finite_hull le_rfl hne hx
      exact ⟨(z,w),⟨hz,hw⟩,h⟩
    · rintro ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ _ (hz i))
  rw [he]
  exact ((isCompact_pi_infinite fun _ : Fin m => hs).prod
    (isCompact_stdSimplex ℝ _)).image (by unfold F; fun_prop)
end Hull

theorem fixed_contacts {d : ℕ} {K : Set (V d)} (hk : IsCompact K) {c : V d} (hc : c ∈ K)
    {f : V d → ℝ} (hf : Continuous f) :
    ∃ (z : Fin (d+2) → V d) (w : Fin (d+2) → ℝ),
      (∀ i, z i ∈ K) ∧ w ∈ stdSimplex ℝ (Fin (d+2)) ∧ ∑ i, w i • z i = c ∧
      ∀ ε : ℝ, 0 < ε → ∃ (L : V d →L[ℝ] ℝ) (b : ℝ),
        (∀ x ∈ K, 0 ≤ f x + L x - b) ∧
        ∑ i, w i * (f (z i) + L (z i) - b) < ε := by
  let F (x : V d) := (x,f x)
  let S := F '' K
  let C := convexHull ℝ S
  have hn : S.Nonempty := ⟨F c,c,hc,rfl⟩
  have hC : IsCompact C := compact_hull (hk.image (continuous_id.prodMk hf)) hn
  have he (x) (hx : x ∈ K) : F x ∈ C := subset_convexHull ℝ S ⟨x,hx,rfl⟩
  have hD := hC.inter_right (isClosed_eq
    (continuous_fst : Continuous (Prod.fst : V d × ℝ → V d)) (continuous_const (y := c)))
  obtain ⟨⟨a,t⟩,⟨hat,ha⟩,hmin⟩ := hD.exists_isMinOn
    ⟨F c,he c hc,rfl⟩ continuous_snd.continuousOn
  change a = c at ha
  subst a
  have hm : Module.finrank ℝ (V d × ℝ) + 1 ≤ d+2 := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
  obtain ⟨p,w,hp',hw,hs⟩ := finite_hull hm hn hat
  choose z hz heq using fun i => hp' i
  have hx : ∑ i, w i • z i = c := by
    have h := congrArg Prod.fst hs
    rw [Prod.fst_sum] at h
    simp only [← heq,F,Prod.smul_fst] at h
    exact h
  have hy : ∑ i, w i * f (z i) = t := by
    have h := congrArg Prod.snd hs
    rw [Prod.snd_sum] at h
    simp only [← heq,F,Prod.smul_snd,smul_eq_mul] at h
    exact h
  refine ⟨z,w,hz,hw,hx,?_⟩
  intro ε hε
  have hout : (c,t-ε) ∉ C := by
    intro hh
    have hle : t ≤ t-ε := hmin (show (c,t-ε) ∈ C ∩ {p | p.1 = c} from ⟨hh,rfl⟩)
    linarith
  obtain ⟨P,u,hlt,hge⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ S) hC.isClosed hout
  let r := P (0,1)
  let Q := P.comp (ContinuousLinearMap.inl ℝ (V d) ℝ)
  have hp (x : V d) (y : ℝ) : P (x,y) = Q x + y*r := by
    change _ = P (x,0) + y • P (0,1)
    rw [← map_smul,← map_add]
    simp
  have ht := hge _ hat
  rw [hp] at hlt ht
  have hr : 0 < r := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hε.le h]
  let L := r⁻¹ • Q
  have hf' (x) (hx : x ∈ K) : 0 ≤ f x + L x - u/r := by
    have h := hge _ (he x hx)
    unfold F at h
    rw [hp] at h
    change 0 ≤ f x + r⁻¹ * Q x - u/r
    rw [sub_nonneg,div_le_iff₀ hr,add_mul,mul_comm r⁻¹,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
    linarith
  refine ⟨L,u/r,hf',?_⟩
  have hL : ∑ i, w i * L (z i) = L c := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L hx
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    hy,hL,← Finset.sum_mul,hw.2,one_mul]
  change t + r⁻¹ * Q c - u/r < ε
  rw [sub_lt_comm,lt_div_iff₀ hr,sub_mul,add_mul,mul_comm r⁻¹,mul_assoc,
    inv_mul_cancel₀ hr.ne',mul_one]
  linarith

theorem near_contacts {d : ℕ} {K : Set (V d)} (hk : IsCompact K) {c : V d} (hc : c ∈ K)
    {f : V d → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : V d →L[ℝ] ℝ) (b : ℝ) (z : Fin (d+2) → V d) (w : Fin (d+2) → ℝ),
      (∀ x ∈ K, 0 ≤ f x + L x - b) ∧ (∀ i, z i ∈ K) ∧
      w ∈ stdSimplex ℝ (Fin (d+2)) ∧ ∑ i, w i • z i = c ∧
      ∑ i, w i * (f (z i) + L (z i) - b) < ε := by
  obtain ⟨z,w,hz,hw,hc',h⟩ := fixed_contacts hk hc hf
  obtain ⟨L,b,hl,he⟩ := h ε hε
  exact ⟨L,b,z,w,hl,hz,hw,hc',he⟩

end Wang
