import BoxWidth
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem whole {p : ℕ} {r : ℝ} (h : pairAt p r) (ha : Rule (9-p))
    {P : Op} (hp : IsProjection p P) {t : ℝ} (ht : 0≤t) (hu : t≤stop p) :
    EntireOrbit (rayState p t P) := by
  obtain ⟨hl,hh,_⟩ := range_at_stop h
  have he := endpoints_monotone (pq h).1 ht hu
  rw [hl,hh] at he
  exact all_in_range (pq h).2 ha (ray_density hp ht).2
    ((ray_range hp ht).weaken he.1 he.2)

theorem before_stop {p : ℕ} {r : ℝ} (h : pairAt p r) (ha : Rule (9-p))
    {P : Op} (hp : IsProjection p P) {t : ℝ} (ht : 0≤t) (hu : t≤stop p) :
    Sep (1+t • P) ↔ PPT (1+t • P) := by
  refine ⟨sep_ppt,fun g => ?_⟩
  have hn : 0<9+(p:ℝ)*t := by positivity
  have he := (whole h ha hp ht hu).at_id.mp (ppt_scale (inv_pos.mpr hn).le g)
  have f := Sep.scale hn.le he
  rwa [rayState,smul_smul,mul_inv_cancel₀ hn.ne',one_smul] at f

theorem close_ray {p : ℕ} {r : ℝ} (h : pairAt p r) (ha : Rule (9-p))
    {P : Op} (hp : IsProjection p P) {t : ℝ} (ht : t ∈ Set.Icc 0 r)
    {X : Op} (hx : Density X) (hd : purity (X-rayState p t P) ≤ (width p)^2) :
    EntireOrbit X := by
  obtain ⟨a,b,c⟩ := room h
  have hw : 0 ≤ width p := by linarith only [c]
  have H := energy_bound (hx.1.isHermitian.sub (ray_density hp ht.1).1.isHermitian) hw hd
  have he := (ray_range hp ht.1).sum H
  rw [show rayState p t P+(X-rayState p t P)=X by abel] at he
  have f := endpoints_monotone (pq h).1 ht.1 ht.2
  exact all_in_range (pq h).2 ha hx.2
    (he.weaken (by linarith only [a,f.1]) (by linarith only [b,f.2]))

theorem least_full {p : ℕ} {r : ℝ} (h : pairAt p r) (ha : Rule (9-p))
    {P U : Op} {s : Idx → ℝ} {e : Nine ≃ Idx}
    (hp : IsProjection p P) (hs : Sorted (rowPT P) U e s)
    (hb : s (e (Fin.last 8)) ≤ 1-price (9-p)) {t : ℝ} (ht : 0≤t) :
    Sep (1+t • P) ↔ 0 ≤ 1+t*s (e (Fin.last 8)) := by
  refine ⟨fun he => (ppt_by_least hp hs ht).mp (sep_ppt he),fun he => ?_⟩
  have h1 : 0<price (9-p)-1 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [price,cash]
  have h2 : t≤stop p := (le_div_iff₀ h1).mpr (by
    linarith only [he,mul_le_mul_of_nonneg_left hb ht])
  exact (before_stop h ha hp ht h2).mpr ((ppt_by_least hp hs ht).mpr he)

end
end Wave.Interval
#print axioms Wave.Interval.whole
#print axioms Wave.Interval.before_stop
#print axioms Wave.Interval.close_ray
#print axioms Wave.Interval.least_full

