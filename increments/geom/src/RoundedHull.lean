import Contact
import SimplexLaw
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A choice of a nearest rounded midpoint for every pair controls
distance to the entire convex hull in the supremum norm. -/
noncomputable section
open SimplexCone Set Metric Filter Topology
namespace Wang.Grid

abbrev Site (d : ℕ) := Fin d → ℤ
variable {d : ℕ}

def cast (a : Site d) : Vec d := fun i => (a i : ℝ)
def index (x : Vec d) : Site d := fun i => ⌊x i⌋

def Rounded (A : Finset (Site d)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∀ i, |a i + b i - 2*c i| ≤ 1

def Cloud (A : Finset (Site d)) := cast '' (A : Set (Site d))
def Mid (C : Set (Vec d)) :=
  ∀ a ∈ C, ∀ b ∈ C, ∃ c ∈ C, ∀ i, |a i + b i - 2*c i| ≤ 1

lemma rounded_indices {K : Set (Vec d)} (hv : Convex ℝ K)
    (A : Finset (Site d)) (he : (A : Set (Site d)) = index '' K) : Rounded A := by
  intro u hu v hv'
  obtain ⟨a,ha,rfl⟩ := (show u ∈ index '' K by rwa [← he])
  obtain ⟨b,hb,rfl⟩ := (show v ∈ index '' K by rwa [← he])
  let z := (1/2:ℝ) • a + (1/2:ℝ) • b
  have hz : z ∈ K := hv ha hb (by norm_num) (by norm_num) (by norm_num)
  refine ⟨index z,show index z ∈ (A : Set (Site d)) by rw [he]; exact mem_image_of_mem _ hz,
    fun i => ?_⟩
  let k := index a i + index b i - 2*index z i
  have hk : (-2:ℝ) < k ∧ (k:ℝ) < 2 := by
    have hh : z i = 1/2*a i+1/2*b i := rfl
    unfold k index
    push_cast
    constructor <;> linarith [Int.floor_le (a i),Int.lt_floor_add_one (a i),
      Int.floor_le (b i),Int.lt_floor_add_one (b i),Int.floor_le (z i),Int.lt_floor_add_one (z i)]
  have hk' : -2 < k ∧ k < 2 := by exact_mod_cast hk
  change |k| ≤ 1
  rw [abs_le]
  omega

lemma cloud_finite (A : Finset (Site d)) : (Cloud A).Finite :=
  A.finite_toSet.image cast

lemma cloud_mid {A : Finset (Site d)} (h : Rounded A) : Mid (Cloud A) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  obtain ⟨c,hc,hh⟩ := h a ha b hb
  refine ⟨cast c,mem_image_of_mem _ hc,fun i => ?_⟩
  unfold cast
  exact_mod_cast hh i

lemma index_error (x : Vec d) : dist (cast (index x)) x ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  unfold cast index
  exact ⟨by linarith [Int.lt_floor_add_one (x i)],by linarith [Int.floor_le (x i)]⟩

def link (a b : Vec d) (t : ℝ) := (1-t) • a + t • b

lemma link_split (a b : Vec d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ ({a,b} : Set (Vec d)), ∃ u ∈ Icc (0:ℝ) 1,
      ∀ i, 2*link a b t i = z i + link a b u i := by
  rcases le_or_gt t (1/2) with h|h
  · refine ⟨a,Or.inl rfl,2*t,⟨by linarith [ht.1],by linarith⟩,fun i => ?_⟩
    simp only [link,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · refine ⟨b,Or.inr rfl,2*t-1,⟨by linarith,by linarith [ht.2]⟩,fun i => ?_⟩
    simp only [link,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

variable {C : Set (Vec d)}

lemma Mid.segment (hm : Mid C) (hc : IsCompact C) {a b : Vec d} (ha : a ∈ C) (hb : b ∈ C)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ p ∈ C, dist (link a b t) p ≤ 1 := by
  have hne : C.Nonempty := ⟨a,ha⟩
  have hp : Continuous fun s => infDist (link a b s) C :=
    (continuous_infDist_pt C).comp (by unfold link; fun_prop)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hp.continuousOn
  obtain ⟨z,hz,u,hu,he⟩ := link_split a b hs
  have hz' : z ∈ C := by
    rcases hz with h|h
    · rwa [show z = a from h]
    · rwa [show z = b from h]
  obtain ⟨q,hq,hq'⟩ := hc.exists_infDist_eq_dist hne (link a b u)
  obtain ⟨c,hc',hh⟩ := hm z hz' q hq
  let M := infDist (link a b s) C
  have hq₀ : dist (link a b u) q ≤ M := hq'.symm.trans_le (hmax hu)
  have hM : M ≤ (1+M)/2 := by
    refine (infDist_le_dist_of_mem hc').trans ?_
    apply (dist_pi_le_iff (by unfold M; linarith [infDist_nonneg (x := link a b s) (s := C)])).mpr
    intro i
    have hu' := (dist_le_pi_dist (link a b u) q i).trans hq₀
    rw [Real.dist_eq,abs_le] at hu' ⊢
    obtain ⟨h1,h2⟩ := abs_le.mp (hh i)
    constructor <;> linarith [he i]
  obtain ⟨p,hp',heq⟩ := hc.exists_infDist_eq_dist hne (link a b t)
  exact ⟨p,hp',heq.symm.trans_le ((hmax ht).trans (by change M ≤ 1; linarith))⟩

lemma Mid.combine (hm : Mid C) (hc : IsCompact C) {a y q : Vec d}
    (ha : a ∈ C) (hq : q ∈ C) {m : ℕ} (he : dist y q ≤ (m:ℝ))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ p ∈ C, dist (link a y t) p ≤ ((m+1:ℕ):ℝ) := by
  obtain ⟨p,hp,h⟩ := hm.segment hc ha hq ht
  refine ⟨p,hp,(dist_triangle _ (link a q t) _).trans ?_⟩
  rw [link,link,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_nonneg ht.1,Nat.cast_add,
    Nat.cast_one]
  exact add_le_add ((mul_le_of_le_one_left dist_nonneg ht.2).trans he) h

lemma Mid.convex_sum (hm : Mid C) (hc : IsCompact C) (m : ℕ)
    (z : Fin (m+1) → Vec d) (hz : ∀ i, z i ∈ C)
    (w : Fin (m+1) → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ p ∈ C, dist (∑ i, w i • z i) p ≤ (m:ℝ) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one] at hs ⊢
    exact ⟨z 0,hz 0,by simp [hs]⟩
  | succ m ih =>
    let t := ∑ i : Fin (m+1), w i.succ
    rw [Fin.sum_univ_succ] at hs ⊢
    have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => hn i.succ
    have ht' : w 0 + t = 1 := hs
    rcases ht.eq_or_lt with h0|h0
    · have hh (i : Fin (m+1)) : w i.succ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun i _ => hn i.succ)).mp h0.symm i (Finset.mem_univ _)
      refine ⟨z 0,hz 0,?_⟩
      simp [hh,show w 0 = 1 by linarith]
      positivity
    let u (i : Fin (m+1)) := w i.succ / t
    have hu : ∑ i, u i = 1 := by
      unfold u
      rw [← Finset.sum_div]
      exact div_self h0.ne'
    obtain ⟨p,hp,he⟩ := ih (fun i => z i.succ) (fun i => hz i.succ)
      u (fun i => div_nonneg (hn i.succ) ht) hu
    have heq : w 0 • z 0 + (∑ i : Fin (m+1), w i.succ • z i.succ) =
        link (z 0) (∑ i, u i • z i.succ) t := by
      rw [link,show 1-t = w 0 by linarith,Finset.smul_sum]
      simp only [u,smul_smul,mul_div_cancel₀ _ h0.ne']
    rw [heq]
    exact hm.combine hc (hz 0) hp he ⟨ht,by linarith [hn 0]⟩

theorem rounded_hull {A : Finset (Site d)} (h : Rounded A) (ha : A.Nonempty)
    {x : Vec d} (hx : x ∈ convexHull ℝ (Cloud A)) :
    ∃ a ∈ A, dist x (cast a) ≤ (d:ℝ) := by
  obtain ⟨b,hb⟩ := ha
  have hne : (Cloud A).Nonempty := ⟨cast b,mem_image_of_mem _ hb⟩
  obtain ⟨z,w,hz,hw,he⟩ := finite_hull (m := d+1)
    (by rw [Module.finrank_pi,Fintype.card_fin]) hne hx
  obtain ⟨p,⟨a,ha,rfl⟩,hp⟩ := (cloud_mid h).convex_sum (cloud_finite A).isCompact d z hz w
    hw.1 hw.2
  exact ⟨a,ha,he ▸ hp⟩

end Wang.Grid
