import ReverseRounding

/- A separating test is incompatible with even one sufficiently cheap
prefix. This formulation permits fractional errors and an adaptive number
of rows. -/

noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d n m k j : ℕ} {K : Set (V d)} {A : Finset (V d)} {r : ℝ} {g : V d → ℝ}

def Affordable (K : Set (V d)) (n m : ℕ) (r : ℝ) : Prop :=
  Even m ∧ 0 < m ∧ 0 ≤ r ∧ r ≤ m ∧
    (m:ℝ) * volume.real K ≤ (n:ℝ) * ((1 - r/m)^d * volume.real (centralPart K))

lemma real_shifted_sum {p : Fin k → V d} {y c : V d}
    (hs : (∑ i, p i) + r • y = ((k:ℝ) + r) • c)
    (hm : m = j+j) (hj : 0 < m) (hn : n = k+m) :
    let t := r / m
    let w := t • y + (1-t) • c
    (∑ i, p i) + j • (w+w) = n • c := by
  intro t w
  have hmt : (m:ℝ)*t = r := mul_div_cancel₀ _ (by positivity)
  have hc : (m:ℝ)*(1-t) = (m:ℝ)-r := by rw [mul_sub,mul_one,hmt]
  rw [smul_add,← add_smul,← hm,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ]
  unfold w
  rw [smul_add,smul_smul,smul_smul,hmt,hc,← add_assoc,hs,← add_smul,hn,Nat.cast_add]
  congr 1
  ring

lemma Gap.not_affordable (h : Gap n K A g) (hk : IsConvexBody K)
    (he : n = k+m) (hpref : PrefixAt K A k r) (hm : Affordable K n m r) : False := by
  obtain ⟨⟨j,hj⟩,hm',hr,hr',hvol⟩ := hm
  obtain ⟨l,hl⟩ : ∃ l, n = l+2 := ⟨n-2,by omega⟩
  subst hl
  obtain ⟨b,hb,hb',hmin⟩ := h.minimum hk
  obtain ⟨p,hp,y,hy,hs⟩ := hpref
  let t := r / m
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hr (Nat.cast_nonneg _),(div_le_one (by positivity)).mpr hr'⟩
  let w := t • y + (1-t) • center K
  have hpair := pair_volume_bound hk h.cont h.nn hmin (fun i => h.contact.inside (hp i))
    (fun i => (h.vanish _ (hp i)).self_of_nhds) (s := w+w)
    (real_shifted_sum hs hj hm' he) (by omega)
  rw [← hj] at hpair
  have hupper : (m:ℝ) * volume.real K ≤ ((l+2:ℕ):ℝ) * volume.real (lens K (w+w)) :=
    hvol.trans (mul_le_mul_of_nonneg_left (displaced_fraction hk hy ht) (Nat.cast_nonneg _))
  have h1 := mul_lt_mul_of_pos_left hb' (show (0:ℝ) < m by positivity)
  have h2 := mul_le_mul_of_nonneg_left hupper hb.le
  have h3 := mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg (α := ℝ) (l+2))
  linarith only [h1,h2,h3]

lemma by_difference (hk : IsConvexBody K) (hd : 0 < d)
    (hm : Even m) (hm' : 0 < m) (hr : 0 ≤ r) (hr' : r ≤ m)
    (hb : (m:ℝ) * ((d:ℝ)+1)^d ≤ (n:ℝ) * (1-r/m)^d * 2^d) :
    Affordable K n m r := by
  refine ⟨hm,hm',hr,hr',?_⟩
  have h1 := mul_le_mul_of_nonneg_left (difference_fraction hk hd) (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_right hb (measureReal_nonneg (μ := volume) (s := centralPart K))
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^d)).mp
  linarith only [h1,h2]

theorem adaptive_count (hk : IsConvexBody K) (hd : 0 < d) (hn : m ≤ n)
    (hr : 0 < r) (hr' : r < d) (hb : (d:ℝ) < r+1)
    (h1 : Affordable K n m r)
    (h2 : (d ≤ m ∧ Affordable K n (m-d) ((d:ℝ)*(d-r))) ∨
      (d ≤ m+1 ∧ Affordable K n (m+1-d) ((d:ℝ)*(d-r)+1))) :
    Exact n K := by
  apply (exact_iff _ hk n).mpr
  by_contra hf
  obtain ⟨A,g,h⟩ := gap_of_failure hk (h1.2.1.trans_le hn) hf
  let k := n-m
  have he : n = k + m := by unfold k; omega
  rcases alternate_prefix hk hd h.contact hr hr' hb k with ha|ha
  · exact h.not_affordable hk he ha h1
  rcases h2 with ⟨hm,h2⟩|⟨hm,h2⟩
  · exact h.not_affordable hk (by omega) ha h2
  · have he' : k+d = k+d-1+1 := by omega
    rw [he'] at ha
    have hp := ha.drop hk h.contact.inside (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hr').le)
    exact h.not_affordable hk (by omega) hp h2

theorem planar_22 (K : Set (V 2)) (hk : IsConvexBody K) (n : ℕ) (hn : 22 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  have hh : (22:ℝ) ≤ n := by exact_mod_cast hn
  apply (exact_iff _ hk n).mp
  apply adaptive_count hk (by decide) (m := 6) (r := 32/25) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · apply by_difference hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num
    linarith
  · left
    refine ⟨by decide,by_difference hk (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) ?_⟩
    norm_num
    linarith

theorem spatial_192 (K : Set (V 3)) (hk : IsConvexBody K) (n : ℕ) (hn : 192 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  have hh : (192:ℝ) ≤ n := by exact_mod_cast hn
  apply (exact_iff _ hk n).mp
  apply adaptive_count hk (by decide) (m := 10) (r := 63/25) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · apply by_difference hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num
    linarith
  · right
    refine ⟨by decide,by_difference hk (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) ?_⟩
    norm_num
    linarith

theorem four_1540 (K : Set (V 4)) (hk : IsConvexBody K) (n : ℕ) (hn : 1540 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  have hh : (1540:ℝ) ≤ n := by exact_mod_cast hn
  apply (exact_iff _ hk n).mp
  apply adaptive_count hk (by decide) (m := 18) (r := 1601/500) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · apply by_difference hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num
    linarith
  · left
    refine ⟨by decide,by_difference hk (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) ?_⟩
    norm_num
    linarith

end Wang
