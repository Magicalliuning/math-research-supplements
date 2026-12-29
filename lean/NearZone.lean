import NearCompact
import NearReject
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

/-- All points, including all orientations of the indicated double spectrum. -/
def segment (p : ℕ) (r : ℝ) : Set Op :=
  (fun z : ℝ × Op => rayState p z.1 z.2) '' (Set.Icc 0 r ×ˢ {P | Proj p P})

theorem mem_segment {p : ℕ} {r t : ℝ} {P : Op} (hp : IsProjection p P)
    (ht : t ∈ Set.Icc (0:ℝ) r) : rayState p t P ∈ segment p r :=
  ⟨(t,P),⟨ht,proj_iff.mpr hp⟩,rfl⟩

theorem compact_segment (p : ℕ) (r : ℝ) : IsCompact (segment p r) := by
  apply (isCompact_Icc.prod (compact_proj p)).image_of_continuousOn
  have h : ContinuousOn (fun z : ℝ × Op => (9+(p:ℝ)*z.1)⁻¹)
      (Set.Icc 0 r ×ˢ {P | Proj p P}) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    rintro ⟨t,P⟩ ⟨ht,_⟩
    have h0 : 0 ≤ t := ht.1
    change 9+(p:ℝ)*t≠0
    positivity
  exact h.smul (show Continuous (fun z : ℝ × Op => (1:Op)+z.1 • z.2) by fun_prop).continuousOn

theorem norm_energy {A : Op} (ha : A.IsHermitian) : ‖A‖^2≤purity A := by
  rw [purity_eq ha,norm_unroll]
  let q := ∑ i, ∑ j, ‖A i j‖^2
  have hq : 0≤q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hq).mp
  rw [Matrix.norm_le_iff (Real.sqrt_nonneg _)]
  intro i j
  apply (Real.le_sqrt (norm_nonneg _) hq).mpr
  exact (Finset.single_le_sum (f:=fun k => ‖A i k‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun l => ∑ k, ‖A l k‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem gap {S : Set Op} (hc : IsCompact S) (he : ∀ X ∈ S, ¬ Scar X) :
    ∃ δ : ℝ, 0<δ ∧ ∀ X Y : Op, X∈S → (Y-X).IsHermitian → purity (Y-X)<δ^2 → ¬ Scar Y := by
  obtain ⟨δ,hd,ho⟩ := hc.exists_thickening_subset_open closed_scar.isOpen_compl
    (show S ⊆ {X | Scar X}ᶜ from he)
  refine ⟨δ,hd,?_⟩
  intro X Y hx hh hy
  apply ho
  apply Metric.mem_thickening_iff.mpr
  refine ⟨X,hx,?_⟩
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hd.le).mp ((norm_energy hh).trans_lt hy)

theorem energy_push {U : Op} (hu : Uᴴ*U=1) (X Y : Op) :
    purity (U*X*Uᴴ-U*Y*Uᴴ)=purity (X-Y) := by
  have ht := ortho_of_cols hu
  have hv : ortho Uᴴ := ortho_of_cols (by rw [conjTranspose_conjTranspose,ht.2])
  have e : U*X*Uᴴ-U*Y*Uᴴ=Uᴴᴴ*(X-Y)*Uᴴ := by
    rw [conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul]
  rw [e,purity,movepair hv,ortho_trace hv]
  rfl

def Around (p : ℕ) (r δ : ℝ) :=
  ∀ (P : Op) (t : ℝ), IsProjection p P → t∈Set.Icc 0 r →
    ∀ X : Op, Density X → purity (X-rayState p t P)<δ^2 →
      (∀ U : Op, Uᴴ*U=1 → (PPT (U*X*Uᴴ) ↔ Sep (U*X*Uᴴ))) ∧
      (Absolutely PPT X ↔ Absolutely Sep X)

theorem segment_gap {p : ℕ} {r : ℝ} (h : pairAt p r) (hf : FaceLaw p r) (hs : AllSep p r) :
    ∃ δ : ℝ, 0<δ ∧ Around p r δ := by
  have he : ∀ X ∈ segment p r, ¬ Scar X := by
    rintro _ ⟨⟨t,P⟩,⟨ht,hp⟩,rfl⟩
    exact outside_segment h (proj_iff.mp hp) ht hf hs
  obtain ⟨δ,hd,hg⟩ := gap (compact_segment p r) he
  refine ⟨δ,hd,?_⟩
  intro P t hp ht X hx hn
  have hclear (B : Op) (hb : Bᴴ*B=1) : ¬ Scar (B*X*Bᴴ) := by
    have H := conjugate_projection hp hb
    apply hg _ _ (mem_segment H ht)
    · exact (hx.1.mul_mul_conjTranspose_same B).isHermitian.sub
        (ray_density H ht.1).1.isHermitian
    · rw [← conjugate_ray hb,energy_push hb]
      exact hn
  have hu (U : Op) (hu : Uᴴ*U=1) : PPT (U*X*Uᴴ) ↔ Sep (U*X*Uᴴ) := by
    refine ⟨?_,sep_ppt⟩
    intro h1
    by_contra h2
    have h0 : 0<(U*X*Uᴴ).trace.re := by
      rw [trace_mul_cycle,hu,one_mul,hx.2,Complex.one_re]; norm_num
    obtain ⟨V,W,hv,hw,hb⟩ := exists_local h1 h0 h2
    let C := carrier V W
    have hc : ortho C := carrier_ortho hv hw
    have hb' : (Cᴴ*U)ᴴ*(Cᴴ*U)=1 := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc Uᴴ C Cᴴ,hc.2,mul_one,hu]
    apply hclear _ hb'
    change Scar (Cᴴ*(U*X*Uᴴ)*C) at hb
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using hb
  exact ⟨hu,⟨fun h1 U hU => (hu _ hU).mp (h1 U hU),fun h1 U hU => (hu _ hU).mpr (h1 U hU)⟩⟩

end
end Wave.Near
#print axioms Wave.Near.compact_segment
#print axioms Wave.Near.norm_energy
#print axioms Wave.Near.gap
#print axioms Wave.Near.segment_gap

