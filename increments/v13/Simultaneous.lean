import Blocking
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace V13
variable {K : Set E}

/-- One packing suffices for any finite set of strictly violated moment bounds. -/
theorem commonPack (h : Body K) {I : Type} [Finite I] (b : I → ℝ) (u : I → E)
    (M : I → ℝ) :
    ∃ s, pack K s ∧ (∀ a ∈ s, a.2 ≤ 1/2) ∧
    ∀ i, M i < aff (b i) (u i) (centroid K) →
      M i < ∑ a ∈ s, a.2^3 * ((1-a.2)*aff (b i) (u i) a.1 + a.2*M i) := by
  classical
  obtain ⟨U,hu,hc,hd,hm⟩ := cover h
  let : Countable U := hc.to_subtype
  let S (a : U) := tile K a
  have sub : (⋃ a : U, S a) ⊆ K :=
    iUnion_subset fun a => tileSub h (hu _ a.property).1
  have eq : K =ᵐ[volume] (⋃ a : U, S a) := by
    rw [ae_eq_set,sdiff_eq_empty.mpr sub,measure_empty]
    exact ⟨by simpa [S,iUnion_subtype] using hm,rfl⟩
  have hd' : Pairwise (Function.onFun Disjoint S) :=
    fun a b ne => hd a.property b.property (fun e => ne (Subtype.ext e))
  have simultaneous : ∀ᶠ s : Finset U in atTop, ∀ i,
      M i < aff (b i) (u i) (centroid K) →
      M i < ∑ a ∈ s, a.val.2^3 * ((1-a.val.2)*aff (b i) (u i) a.val.1 + a.val.2*M i) := by
    apply eventually_all.mpr
    intro i
    by_cases bad : M i < aff (b i) (u i) (centroid K)
    · let d := (aff (b i) (u i) (centroid K) - M i)/2
      have hd : 0 < d := by unfold d; linarith
      let f := aff (b i-d) (u i)
      have shift (x) : f x = aff (b i) (u i) x - d := by unfold f aff; ring
      have target : f (centroid K) = M i + d := by rw [shift]; unfold d; ring
      have lim : Tendsto (fun s : Finset U => ∑ a ∈ s, ∫ x in S a, f x) atTop
          (𝓝 (∫ x in K, f x)) := by
        rw [setIntegral_congr_set eq]
        exact hasSum_integral_iUnion (fun a : U => (tileCompact h a.val).measurableSet)
          hd' ((affInt h.compact _ _).mono_set sub)
      have high : mass K * M i < ∫ x in K, f x := by
        rw [show (∫ x in K, f x) = mass K * f (centroid K) from affMean h _ _,target]
        exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hd) h.pos
      filter_upwards [(tendsto_order.mp lim).1 _ high] with s hs
      intro _
      apply (mul_lt_mul_iff_right₀ h.pos).mp
      rw [Finset.mul_sum]
      refine lt_of_lt_of_le hs (Finset.sum_le_sum ?_)
      intro a _
      have ha := hu _ a.property
      change (∫ x in tile K a.val, aff (b i-d) (u i) x) ≤ _
      unfold f at target shift
      rw [pieceMean h a.val ha.1.2.1,target,shift]
      apply mul_le_mul_of_nonneg_left _ h.pos.le
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.1.2.1.le 3)
      linarith only [mul_nonneg (sub_nonneg.mpr ha.2) hd.le]
    · exact Eventually.of_forall (fun _ ne => (bad ne).elim)
  obtain ⟨s,hs⟩ := simultaneous.exists
  let T := s.image (fun a : U => a.val)
  have incl : ∀ a ∈ T, a ∈ U := by
    intro a ha; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha; exact y.property
  have p : pack K T :=
    ⟨fun a ha => (hu _ (incl a ha)).1, fun _ ha _ hb ne => hd (incl _ ha) (incl _ hb) ne⟩
  refine ⟨T,p,fun a ha => (hu _ (incl a ha)).2,fun i bad => ?_⟩
  unfold T
  rw [Finset.sum_image (fun _ _ _ _ e => Subtype.ext e)]
  exact hs i bad

variable {ι : Type} {v : ι → E}

/-- Projection above the level of a reference vertex. -/
def projection (v : ι → E) (i j k : ι) (x : E) :=
  aff (-inner ℝ (v j-v i) (v k)) (v j-v i) x

def survives (v : ι → E) (s : Finset Tile) (i j : ι) :=
  ∀ k, (∀ l, 0 ≤ projection v i j k (v l)) →
    ∑ a ∈ s, a.2^3 * ((1-a.2)*projection v i j k a.1 + a.2*projection v i j k (v i))
      ≤ projection v i j k (v i)

theorem arrow.survivesPack {s : Finset Tile} (p : pack (hull v) s) {i j : ι}
    (a : arrow v i j) : survives v s i j :=
  fun _ hk => a _ hk s p

/-- A single finite family recovers every weak blocker, including equality cases.
It is independent of the chosen root and of the chosen parent map. -/
theorem exactGraphOnHull [Fintype ι] (h : Body (hull v)) :
    ∃ s, pack (hull v) s ∧ (∀ a ∈ s, a.2 ≤ 1/2) ∧
      ∀ i j, survives v s i j ↔ blocked (centroid (hull v)) (v i) (v j) := by
  classical
  let u (q : ι × ι × ι) := v q.2.1 - v q.1
  let b (q : ι × ι × ι) := -inner ℝ (u q) (v q.2.2)
  let M (q : ι × ι × ι) := aff (b q) (u q) (v q.1)
  obtain ⟨s,ps,hs,all⟩ := commonPack h b u M
  refine ⟨s,ps,hs,fun i j => ⟨?_,fun e k hk =>
    budget_of_mean h (affHull hk) ((affBlock _).mpr e) s ps⟩⟩
  intro test
  obtain ⟨k,_,lo⟩ := Finset.exists_min_image Finset.univ
    (fun l => inner ℝ (v j-v i) (v l)) ⟨i,Finset.mem_univ i⟩
  have nz (l) : 0 ≤ projection v i j k (v l) := by
    unfold projection aff; linarith only [lo l (Finset.mem_univ l)]
  exact (affBlock (b (i,j,k))).mp (le_of_not_gt fun bad =>
    (test k nz).not_gt (all (i,j,k) bad))

theorem exactGraph [Fintype ι] (h : Shape v) :
    ∃ s, pack (hull v) s ∧ (∀ a ∈ s, a.2 ≤ 1/2) ∧
      ∀ i j, survives v s i j ↔ blocked (centroid (hull v)) (v i) (v j) :=
  exactGraphOnHull h.body

end V13
