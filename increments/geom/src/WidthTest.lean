import TailComparison

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
namespace Wang.Strip

variable {f g : ℝ → ℝ} {m b : ℝ} {n : ℕ}

/-- Transfer the normalized scalar slope lemma to [0,b], with the same
affine adjustment of the test on the full interval [0,1]. -/
lemma scaled_slope (hn : 2 ≤ n) (hm : 0 < m) (hb : 2*m < b) (hs : b ≤ n*m)
    (hf : Continuous f)
    (ht : ∀ x : Vec n, (∀ i, x i ∈ Icc (0:ℝ) b) → (∑ i, x i) = n*m → 0 ≤ ∑ i, f (x i)) :
    ∃ a : ℝ, (∀ t ∈ Icc (0:ℝ) b, 0 ≤ primitive (shifted f m a) t) ∧
      ∀ t ∈ Icc (0:ℝ) m, primitive (shifted f m a) t ≤ primitive (shifted f m a) (2*m-t) := by
  have hb' : 0 < b := by linarith
  let F := fun t => f (b*t)
  let u := m/b
  have hF : Continuous F := hf.comp (continuous_const.mul continuous_id)
  have hu : 2*u ∈ Ioo (0:ℝ) 1 := by
    unfold u
    rw [← mul_div_assoc]
    exact ⟨by positivity,(div_lt_one hb').mpr hb⟩
  have ht' : Tested n (n*u) F := by
    intro x hx he
    apply ht (fun i => b*x i)
    · intro i
      exact ⟨mul_nonneg hb'.le (hx i).1,mul_le_of_le_one_right hb'.le (hx i).2⟩
    · rw [← Finset.mul_sum,he,mul_left_comm,show b*u=m from mul_div_cancel₀ _ hb'.ne']
  have hs' : 1 ≤ n*u := by
    unfold u
    rw [← mul_div_assoc]
    exact (one_le_div hb').mpr hs
  obtain ⟨a,hp,hr⟩ := scalar_slope hn hs' hu hF ht'
  let G := shifted f m (a/b)
  have he (t : ℝ) :
      b * primitive (shifted F u a) (t/b) = primitive G t := by
    have hi : shifted F u a = fun x => G (b*x) := by
      funext x
      unfold shifted F G u shifted
      field_simp
    rw [hi,primitive,← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left,
      mul_zero,mul_div_cancel₀ _ hb'.ne']
    rfl
  refine ⟨a/b,?_,?_⟩
  · intro t ht
    rw [← show b * primitive (shifted F u a) (t/b) = primitive (shifted f m (a/b)) t from he t]
    exact mul_nonneg hb'.le (hp _ ⟨div_nonneg ht.1 hb'.le,(div_le_one hb').mpr ht.2⟩)
  intro t ht
  change primitive G t ≤ primitive G (2*m-t)
  rw [← he,← he,sub_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hr _ ⟨div_nonneg ht.1 hb'.le,
    div_le_div_of_nonneg_right ht.2 hb'.le⟩) hb'.le

lemma Pass.shift (h : Pass g m n f) (a : ℝ) : Pass g m n (shifted f m a) := by
  intro x hx
  simp only [shifted, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,hx.2.1,sub_self,mul_zero,sub_zero]
  exact h _ hx

lemma shift_mean (hg : Width g) (hf : Continuous f) (a : ℝ) :
    (∫ t in (0:ℝ)..1, g t * shifted f (mean g) a t) = ∫ t in (0:ℝ)..1, g t * f t := by
  have he : (fun t => g t * shifted f (mean g) a t) =
      (fun t => g t * f t - 2*a*((t-mean g)*g t)) := by
    funext t; unfold shifted; ring
  have hi : Continuous (fun t => g t * f t) := hg.cont.mul hf
  have hj : Continuous (fun t => 2*a*((t-mean g)*g t)) :=
    continuous_const.mul (hg.moment_cont _)
  rw [he,intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
    (hj.intervalIntegrable _ _),intervalIntegral.integral_const_mul,hg.moment,mul_zero,sub_zero]

lemma constant_test (hg : Width g) (h : ∀ x ∈ Icc (0:ℝ) 1, g x = 1)
    (hn : 2 ≤ n) (hf : Continuous f) (ht : Pass g (mean g) n f) :
    0 ≤ ∫ t in (0:ℝ)..1, g t * f t := by
  have he : mean g = 1/2 := by
    have hh : (∫ x in (0:ℝ)..1, (x-mean g)*g x) = ∫ x in (0:ℝ)..1, (x-mean g) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx; simp [h x hx]
    rw [hg.moment,intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul] at hh
    linarith
  have htest : Tested n (n*(1/2)) f := by
    intro x hx hsum
    refine ht _ ⟨hx,by rw [he]; exact hsum,?_⟩
    intro i
    simp only [fun j => h _ (hx j),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one]
    exact_mod_cast hn
  have hi := symmetric_interval hn (u := 1/2) (by norm_num) hf htest
    (s := 0) ⟨le_rfl,by norm_num⟩
  rw [show (2:ℝ)*(1/2)-0=1 by norm_num] at hi
  apply hi.trans_eq
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  simp [h x hx]

lemma large_legal (hg : Width g) (hn : 4 ≤ n) (hm : m ≤ 1/2)
    {x : Vec n} (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (he : ∑ i, x i = n*m) :
    x ∈ Legal g m n := by
  refine ⟨hx,he,?_⟩
  intro i
  have hlow := Finset.sum_le_sum (s := Finset.univ) fun j _ => hg.lower (hx j)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,he] at hlow
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  linarith [hg.upper (hx i),mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]

theorem width_test (hg : Width g) (hn : 3 ≤ n)
    (hf : Continuous f) (ht : Pass g (mean g) n f) :
    0 ≤ ∫ t in (0:ℝ)..1, g t * f t := by
  rcases hg.constant_or_strict with h|h
  · exact constant_test hg h (by omega) hf ht
  have hm : 0 < mean g := by linarith [hg.mean_lower]
  rcases hn.eq_or_lt with he|hl
  · subst n
    obtain ⟨b,hb⟩ := hg.cutoff rfl h
    have h3 : b ≤ (↑(3:ℕ):ℝ)*mean g := by norm_num; linarith [hb.right,hg.mean_lower]
    obtain ⟨a,hp,hs⟩ := scaled_slope (n := 3) (by decide) hm hb.left h3 hf
      (fun x hx hy => ht _ (hb.legal hg hx (by simpa using hy)))
    rw [← shift_mean hg hf a]
    exact tail_comparison hg (shifted_cont hf _ _) hb (ht.shift a) hp hs
  · have h4 : 4 ≤ n := hl
    have h1 : 1 ≤ (n:ℝ)*mean g := by
      have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
      linarith [mul_le_mul_of_nonneg_right h3 hm.le,hg.mean_lower]
    obtain ⟨a,hp,_⟩ := scaled_slope (by omega : 2 ≤ n) hm (b := 1) (by linarith)
      h1 hf (fun x hx hy => ht _ (large_legal hg h4 h.le hx hy))
    rw [← shift_mean hg hf a]
    let G := shifted f (mean g) a
    have hmon := balance_mono hg.cont (shifted_cont hf _ _) hg.anti hp
    have hz : balance g G 0 = 0 := by simp [balance,frozen,primitive]
    have hpos : 0 ≤ balance g G 1 := hz.symm.trans_le
      (hmon (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
    exact hpos.trans (sub_le_self _ (mul_nonneg hg.finish (hp _ (right_mem_Icc.mpr zero_le_one))))

end Wang.Strip
