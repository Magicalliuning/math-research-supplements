import BoxDecision
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem InRange.rescale {a b c : ℝ} {X : Op} (h : InRange a b X) (hc : 0≤c) :
    InRange (c*a) (c*b) (c • X) := by
  have l := h.1.smul hc
  have u := h.2.smul hc
  rw [smul_sub,smul_smul] at l u
  exact ⟨l,u⟩

theorem raw_in_range {k : ℕ} (hk : Valid k) (ha : Rule k) {X : Op} {n : ℝ}
    (hn : 0<n) (ht : X.trace=n)
    (hh : InRange (n*floorD k) (n*ceilD k) X)
    (hg : (rowPT X).PosSemidef) : Sep X := by
  have hf : 0≤floorD k := by
    rcases hk with rfl|rfl|rfl <;> norm_num [floorD,scaleD,price,cash]
  have hx : X.PosSemidef := by
    have hi : (1:Op).PosSemidef := PosSemidef.one
    simpa only [sub_add_cancel] using hh.1.add (hi.smul (mul_nonneg hn.le hf))
  have hb := hh.rescale (inv_pos.mpr hn).le
  rw [inv_mul_cancel_left₀ hn.ne',inv_mul_cancel_left₀ hn.ne'] at hb
  have he : (n⁻¹ • X).trace=1 := by
    rw [trace_smul,Complex.real_smul,ht,← Complex.ofReal_mul,inv_mul_cancel₀ hn.ne',Complex.ofReal_one]
  have hf := in_range hk ha he hb (ppt_scale (inv_pos.mpr hn).le ⟨hx,hg⟩)
  have hh' := Sep.scale hn.le hf
  rwa [smul_smul,mul_inv_cancel₀ hn.ne',one_smul] at hh'

/-- Guaranteed coefficient of the partial transpose of an arbitrary state. -/
def allowance (p : ℕ) (t : ℝ) : ℝ := (1-t*(price (9-p)-1))/3

theorem allowance_pos {p : ℕ} {r : ℝ} (h : pairAt p r) : 0 < allowance p r := by
  have h4 := t4_bracket.2
  have h5 := t5_bracket.2
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [allowance,price,cash] <;> linarith only [h4,h5]

theorem allowance_range {p : ℕ} {r : ℝ} (h : pairAt p r) {s t : ℝ} (hs : 0 ≤ s)
    (hu : s ≤ allowance p t) :
    (9+(p:ℝ)*t+s)*floorD (9-p) ≤ 1+(-s) ∧ 1+t+s ≤ (9+(p:ℝ)*t+s)*ceilD (9-p) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [floorD,ceilD,price,cash,scaleD,allowance] at hu ⊢ <;>
    constructor <;> linarith only [hs,hu]

theorem raw_project {p : ℕ} {P : Op} (hp : IsProjection p P) {t : ℝ} (ht : 0≤t) :
    InRange 1 (1+t) (1+t • P) := by
  have a : (1:Op)+t • P-(1:ℝ) • (1:Op) = t • P := by module
  have b : (1+t) • (1:Op)-(1+t • P) = t • ((1:Op)-P) := by module
  rw [InRange,a,b]
  exact ⟨(project_pos hp.1 hp.2.1).smul ht,
      (project_pos (isHermitian_one.sub hp.1) (compl_idem hp.2.1)).smul ht⟩

theorem density_range {Y : Op} (hy : Density Y) {s : ℝ} (hs : 0≤s) :
    InRange (-s) s (s • rowPT Y) := by
  have hw : Normal (rowPT Y) := normal_pt ⟨bp_pos hy.1,hy.2⟩
  have hq : purity (rowPT Y) ≤ (1:ℝ)^2 := by simpa only [one_pow] using trace_normal hw
  simpa only [mul_neg,mul_one] using (energy_bound hw.1.1 (by norm_num) hq).rescale hs

theorem extra_sep {p : ℕ} {r : ℝ} (h : pairAt p r) (ha : Rule (9-p))
    {P Y : Op} (hp : IsProjection p P) (hy : Density Y) {s t : ℝ}
    (ht : 0≤t) (hg : PPT (1+t • P)) (hs : 0≤s) (hu : s≤allowance p t) :
    Sep (1+t • P+s • rowPT Y) := by
  have hb := allowance_range h hs hu
  have hn : 0 < 9+(p:ℝ)*t+s := by positivity
  refine raw_in_range (pq h).2 ha hn ?_ (((raw_project hp ht).sum (density_range hy hs)).weaken
    hb.1 hb.2) ?_
  · have h1 : (1:Op).trace = 9 := by
      rw [trace_one,Fintype.card_prod,Fintype.card_fin]
      norm_num
    rw [trace_add,trace_add,trace_smul,trace_smul,trace_pt,hy.2,h1,
        trace_rank hp.1 hp.2.1,hp.2.2,Complex.real_smul,Complex.real_smul]
    push_cast
    ring
  · have he : rowPT (1+t • P+s • rowPT Y) = rowPT (1+t • P)+s • Y := by
      ext i j; rfl
    rw [he]
    exact hg.2.add (hy.1.smul hs)

end
end Wave.Interval
#print axioms Wave.Interval.raw_in_range
#print axioms Wave.Interval.allowance_pos
#print axioms Wave.Interval.extra_sep
