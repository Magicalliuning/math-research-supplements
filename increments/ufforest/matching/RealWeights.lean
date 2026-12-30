import UniformLabels

/-! From the original simple graph inequality to arbitrary nonnegative
real activities, by repeated series subdivision and parallel labels.
Liuning Peng with OpenAI Codex (GPT-6). Compare I. Kortchemski,
Negative correlation at large fugacity in random spanning forests.
This is an independent implementation in the forest extension vocabulary. -/

noncomputable section
namespace ForestStability.SeriesWords
open ForestWords ForestWords.Four Filter Topology

theorem mesh (h : AllForests) (n : ℕ) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1/((n:ℝ)+1) ∧ At z := by
  induction n with
  | zero => exact ⟨1,zero_lt_one,by norm_num,start h⟩
  | succ n ih =>
    obtain ⟨z,hz,bound,k⟩ := ih
    refine ⟨attenuate z,by unfold attenuate; positivity,?_,transport hz k⟩
    calc
      attenuate z ≤ z/2 := by
        unfold attenuate
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hz]
      _ ≤ (1/((n:ℝ)+1))/2 := by gcongr
      _ ≤ 1/(((n+1:ℕ):ℝ)+1) := by
        push_cast
        field_simp
        linarith

variable {W : Type} [Fintype W]

lemma count_continuous (Q : Set (Sym2 W)) : Continuous (fun w : Sym2 W → ℝ => wZ w Q) := by
  unfold wZ
  apply continuous_finsetSum
  intro F _
  split_ifs
  · exact continuous_finsetProd _ (fun g _ => continuous_apply g)
  exact continuous_const

lemma gap_continuous (e f : Sym2 W) : Continuous (fun w : Sym2 W → ℝ => gap w e f) :=
  ((count_continuous {e}).mul (count_continuous {f})).sub
    ((count_continuous ∅).mul (count_continuous {e,f}))

theorem realGap (h : AllForests) (w : Sym2 W → ℝ) (hw : ∀ g, 0 ≤ w g)
    (e f : Edge W) (cl : clean [e,f]) :
    0 ≤ gap w (lab e) (lab f) := by
  classical
  choose z hz ub k using mesh h
  let r (n : ℕ) (g : Sym2 W) : ℝ := (⌊w g/z n⌋₊ : ℕ)
  let a (n : ℕ) (g : Sym2 W) : ℝ := z n * r n g
  have law (n : ℕ) : 0 ≤ gap (a n) (lab e) (lab f) :=
    lattice (k n) (r n) (fun _ => ⟨_,rfl⟩) e f cl
  have lim : Tendsto a atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun g => ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have u : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [u.eventually (gt_mem_nhds hε)] with n hn
    have p := hz n
    have low : r n g * z n ≤ w g := (le_div_iff₀ p).mp
      (Nat.floor_le (div_nonneg (hw g) p.le))
    have high : w g < (r n g + 1) * z n := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
    have l := (ub n).trans_lt hn
    change dist (z n * r n g) (w g) < ε
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [low,high,l,hε]
  exact ge_of_tendsto ((gap_continuous (lab e) (lab f)).continuousAt.tendsto.comp lim)
    (Eventually.of_forall law)

theorem universal (h : AllForests) (w : Sym2 W → ℝ) (hw : ∀ g, 0 ≤ w g)
    (a b c d : W) (ab : a ≠ b) (cd : c ≠ d) (ne : s(a,b) ≠ s(c,d)) :
    0 ≤ gap w s(a,b) s(c,d) := by
  have cl : clean [(a,b),(c,d)] := by
    refine ⟨?_,?_⟩
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact ab
      exact cd
    · simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_singleton]
      exact ⟨ne,by simp⟩
  exact realGap h w hw (a,b) (c,d) cl

theorem matching_iff : AllForests ↔ H2_matching := by
  constructor
  · intro h W _ _ _ w hw a b c d ab ac ad _ _ cd _ _ _ _
    exact sub_nonneg.mp (universal h w hw a b c d ab cd (by simp [ac,ad]))
  intro h
  exact forward (shield_of_matching h)

end ForestStability.SeriesWords
