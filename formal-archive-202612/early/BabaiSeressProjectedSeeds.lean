import BabaiSeressOrbitCommutators

/-! # Extracting a pure mark from a short word with a sparse tail -/

namespace BabaiSeressProjectedSeeds

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressPureProduct
  BabaiSeressMarkedKernels BabaiSeressOrbitQuotients BabaiSeressConjectures
  BabaiSeressOrbitCommutators
open scoped Classical

/-- The alphabet in the image may include additional letters, provided each
comes with an ambient lift of the indicated cost. -/
theorem lift_with_cost {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    {S : Set G} {T : Set Q} {R K : ℕ}
    (letters : ∀ t∈T, ∃ g : G, f g=t ∧ Short S K g) {q : Q} (qc : Short T R q) :
    ∃ g : G, f g=q ∧ Short S (K*R) g := by
  let Γ := cayleyGraph T
  have d : Γ.edist 1 q ≤ R := by simpa [Γ] using qc 1
  have reach := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) d)
  obtain ⟨path,len⟩ := reach.exists_walk_length_eq_dist
  rw [← reach.coe_dist_eq_edist,← len] at d
  have liftWalk {x y : Q} (p : Γ.Walk x y) :
      ∃ g : G, f g=x⁻¹*y ∧ Short S (K*p.length) g := by
    induction p with
    | nil => exact ⟨1,by simp,fun _ => by simp⟩
    | @cons x y z edge rest ih =>
      obtain ⟨v,eq,vc⟩ := ih
      change (cayleyGraph T).Adj x y at edge
      rw [cayleyGraph,SimpleGraph.fromRel_adj] at edge
      have step : ∃ u : G, f u=x⁻¹*y ∧ Short S K u := by
        rcases edge.2 with forward|back
        · exact letters _ forward
        · obtain ⟨u,hu,uc⟩ := letters _ back
          exact ⟨u⁻¹,by simp [hu],short_inv uc⟩
      obtain ⟨u,hu,uc⟩ := step
      exact ⟨u*v,by simp [hu,eq,mul_assoc],by
        simpa only [SimpleGraph.Walk.length_cons,Nat.mul_succ,Nat.add_comm K] using short_mul uc vc⟩
  obtain ⟨g,hg,gc⟩ := liftWalk path
  exact ⟨g,by simpa using hg,short_mono (Nat.mul_le_mul_left K (by exact_mod_cast d)) gc⟩

/-- Only the diameter for the projection of this particular generating set
enters. The nondiscrete fiber costs at most one additional Cayley edge. -/
theorem pure_of_projected_diameter {Q : Type*} [Group Q] [Fintype Q]
    {T : Set (Mark × Q)} (gen : Subgroup.closure T=⊤) {R : ℕ}
    (diam : (cayleyGraph ((MonoidHom.snd Mark Q) '' T)).diam ≤ R) :
    ∃ a : Mark, a≠1 ∧ Short T (2*R+1) (a,(1 : Q)) := by
  let f := MonoidHom.snd Mark Q
  let mark := MonoidHom.fst Mark Q
  have gt : Subgroup.closure (f '' T)=⊤ := by
    rw [← MonoidHom.map_closure,gen]
    exact Subgroup.map_top_of_surjective _ (fun q => ⟨(1,q),rfl⟩)
  have reps (q : Q) : ∃ g : Mark × Q, f g=q ∧ Short T R g := by
    have letters : ∀ t∈f '' T, ∃ g, f g=t ∧ Short T 1 g := by
      rintro _ ⟨g,hg,rfl⟩
      exact ⟨g,rfl,short_generator hg⟩
    simpa only [one_mul] using lift_with_cost f letters
      (BabaiSeressOrderWindow.short_of_cayley_diameter gt diam q)
  have : Nontrivial Mark := alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨a,an⟩ := exists_ne (1 : Mark)
  have mismatch : ¬ f.ker ≤ mark.ker := fun inc => an (inc (show (a,(1 : Q))∈f.ker from rfl))
  obtain ⟨w,eq,wn,wc⟩ := local_relation_of_section (MonoidHom.id _) mark f gen
    (fun t ht => short_generator ht) reps mismatch
  exact ⟨w.1,wn,(show w=(w.1,1) from Prod.ext rfl eq) ▸ wc⟩

def seedCost (m W : ℕ) : ℕ :=
  2*(m*(4*(W+2*(2*m^6+m^3))*m^12+2*m^3))+1

/-- A nonidentity tail with quarter support controls the projected Cayley
diameter. An identity tail already gives the desired pure element. -/
theorem pure_of_sparse_tail {m W : ℕ} (large : 400 ≤ m) {T : Set (Mark × A m)}
    (gen : Subgroup.closure T=⊤) {w : Mark × A m} (nontrivial : w≠1)
    (wc : Short T W w) (small : 4*w.2.val.support.card ≤ m) :
    ∃ a : Mark, a≠1 ∧ Short T (seedCost m W) (a,(1 : A m)) := by
  have budget : W ≤ seedCost m W := by
    unfold seedCost
    have one : 0 < m^12 := pow_pos (by omega) _
    have le : W ≤ 4*(W+2*(2*m^6+m^3))*m^12 :=
      (show W ≤ 4*(W+2*(2*m^6+m^3)) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have endLe := Nat.le_mul_of_pos_left (4*(W+2*(2*m^6+m^3))*m^12+2*m^3) (show 0 < m by omega)
    omega
  by_cases eq : w.2=1
  · exact ⟨w.1,fun h => nontrivial (Prod.ext h eq),
      short_mono budget ((show w=(w.1,1) from Prod.ext rfl eq) ▸ wc)⟩
  let f := MonoidHom.snd Mark (A m)
  let U := f '' T
  have gu : Subgroup.closure U=⊤ := by
    rw [show U=f '' T from rfl,← MonoidHom.map_closure,gen]
    exact Subgroup.map_top_of_surjective _ (fun q => ⟨(1,q),rfl⟩)
  have projected : Short U W w.2 := by
    change Short (f '' T) W (f w)
    simpa only [one_mul] using map_short_word f
      (fun t ht => short_generator (Set.mem_image_of_mem f ht)) wc
  obtain ⟨c,hc,cc⟩ := BabaiSeressQuarterSupport.three_cycle_of_quarter_support gu
    (by simpa using large) w.2 projected eq (by simpa using small)
  have d := diameter_of_one_short_three_cycle gu (by simpa using (show 5 ≤ m by omega)) hc cc
  rw [Fintype.card_fin] at d
  have support := Finset.card_le_univ w.2.val.support
  rw [Fintype.card_fin] at support
  exact pure_of_projected_diameter gen (d.trans (by gcongr))

/-- The complement is taken after the union of the selected orbits, so
overlap or duplicate orbit representatives do not invalidate the estimate. -/
theorem pure_of_orbit_coverage {m r L B : ℕ} (large : 400 ≤ m)
    {T : Set (Mark × A m)} (gen : Subgroup.closure T=⊤)
    {u v : Mark × A m} (uc : Short T L u) (vc : Short T L v)
    (generates : Subgroup.closure ({u.1,v.1} : Set Mark)=⊤) (pos : 0 < r)
    (base : Fin r → Fin m) (test : ∀ i, Passes u v B (base i))
    (covered : 4*(univ.filter (fun y => ∀ i, y∉Orbit (tailAction u v) (base i))).card ≤ m) :
    ∃ a : Mark, a≠1 ∧ Short T (seedCost m (4*r^2*(4*(L*B)+2*(L*59)))) (a,(1 : A m)) := by
  obtain ⟨w,wn,wc,fixes⟩ := pair_fixes_orbits uc vc generates pos base test
  apply pure_of_sparse_tail large gen (fun h => wn (congrArg Prod.fst h)) wc
  apply (Nat.mul_le_mul_left _ (card_le_card ?_)).trans covered
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,fun i h => mem_support.mp hy (fixes i y h)⟩

end BabaiSeressProjectedSeeds
