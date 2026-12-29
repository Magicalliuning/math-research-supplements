import PairReserve

/-!
The sufficient count is explicit for every convex body. For a body K
we retain the actual central intersection volume as a parameter.
-/

noncomputable section
open MeasureTheory Set Filter
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d n m k j : ℕ} {K : Set (V d)}

lemma shifted_sum {p : Fin k → V d} {y c : V d}
    (hs : (∑ i, p i) + (d:ℝ) • y = ((k:ℝ) + d) • c)
    (hm : m = j+j) (hj : 0 < m) (hn : n = k+m) :
    let t := (d:ℝ) / m
    let w := t • y + (1-t) • c
    (∑ i, p i) + j • (w+w) = n • c := by
  intro t w
  have hmt : (m:ℝ)*t = d := mul_div_cancel₀ _ (by positivity)
  have hc : (m:ℝ)*(1-t) = (m:ℝ)-d := by rw [mul_sub,mul_one,hmt]
  rw [smul_add,← add_smul,← hm,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ]
  unfold w
  rw [smul_add,smul_smul,smul_smul,hmt,hc,← add_assoc,hs,← add_smul,hn,Nat.cast_add]
  congr 1
  ring

theorem sufficient_count (hk : IsConvexBody K) (hd : 0 < d)
    (hm : Even m) (hr : d ≤ m) (hn : m ≤ n)
    (hvol : (m:ℝ) * volume.real K ≤
      (n:ℝ) * ((1 - (d:ℝ)/m)^d * volume.real (centralPart K))) : Exact n K := by
  have hm' : 0 < m := hd.trans_le hr
  have hn' : 0 < n := hm'.trans_le hn
  obtain ⟨j,hj⟩ := hm
  have htwo : 2 ≤ n := by omega
  obtain ⟨l,hl⟩ : ∃ l, n = l+2 := ⟨n-2,by omega⟩
  subst n
  apply (exact_iff K hk _).mpr
  by_contra hf
  obtain ⟨A,g,h⟩ := gap_of_failure hk hn' hf
  obtain ⟨b,hb,hb',hmin⟩ := h.minimum hk
  let k := l+2-m
  obtain ⟨p,hp,y,hy,hs⟩ := reserve hk hd h.contact k
  let t := (d:ℝ) / m
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold t; positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hr)⟩
  let w := t • y + (1-t) • center K
  have he : l+2 = k + m := by unfold k; omega
  have hpair := pair_volume_bound hk h.cont h.nn hmin (fun i => h.contact.inside (hp i))
    (fun i => (h.vanish _ (hp i)).self_of_nhds) (s := w+w)
    (shifted_sum hs hj hm' he) (by omega)
  rw [← hj] at hpair
  have hupper : (m:ℝ) * volume.real K ≤ ((l+2:ℕ):ℝ) * volume.real (lens K (w+w)) :=
    hvol.trans (mul_le_mul_of_nonneg_left (displaced_fraction hk hy ht) (Nat.cast_nonneg _))
  have h1 := mul_lt_mul_of_pos_left hb' (show (0:ℝ) < m by positivity)
  have h2 := mul_le_mul_of_nonneg_left hupper hb.le
  have h3 := mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg (α := ℝ) (l+2))
  linarith only [h1,h2,h3]

theorem explicit_count (d : ℕ) (K : Set (V d)) (n : ℕ)
    (hd : 1 ≤ d) (hk : IsConvexBody K) (hn : d * (d+1)^(d+1) ≤ n) : Exact n K := by
  let m := d*(d+1)
  have hm : d ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  have hn' : m * (d+1)^d ≤ n := by
    unfold m
    rw [pow_succ, mul_comm ((d+1)^d),← mul_assoc] at hn
    exact hn
  have hmn : m ≤ n := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (d+1)^d)).trans hn'
  apply sufficient_count hk hd (Nat.even_mul_succ_self d) hm hmn
  have hd' : (0:ℝ) < d := by positivity
  have hdiv : 1 - (d:ℝ) / (↑m:ℝ) = (d:ℝ) / (d+1) := by
    simp only [m,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have hfrac : ((d:ℝ) / (d+1))^d * ((d:ℝ)⁻¹)^d =
      (((d:ℝ)+1)^d)⁻¹ := by
    rw [← mul_pow,div_mul_eq_mul_div,mul_inv_cancel₀ hd'.ne',one_div,inv_pow]
  have hcast : (m:ℝ) * ((d:ℝ)+1)^d ≤ n := by exact_mod_cast hn'
  change (m:ℝ) * volume.real K ≤ (n:ℝ) * ((1-(d:ℝ)/m)^d * volume.real (centralPart K))
  rw [hdiv]
  calc
    _ ≤ ((n:ℝ) * (((d:ℝ)+1)^d)⁻¹) * volume.real K := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hcast)
        measureReal_nonneg
    _ = (n:ℝ) * (((d:ℝ)/(d+1))^d * (((d:ℝ)⁻¹)^d * volume.real K)) := by
      rw [mul_assoc,← hfrac,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (central_fraction hk hd) (by positivity)) (by positivity)

theorem planar_54 (K : Set (V 2)) (hk : IsConvexBody K) (n : ℕ) (hn : 54 ≤ n) :
    CompletelyMixable n (uniformOn K) :=
  (exact_iff K hk n).mp (explicit_count 2 K n (by decide) hk hn)

theorem spatial_768 (K : Set (V 3)) (hk : IsConvexBody K) (n : ℕ) (hn : 768 ≤ n) :
    CompletelyMixable n (uniformOn K) :=
  (exact_iff K hk n).mp (explicit_count 3 K n (by decide) hk hn)

end Wang
