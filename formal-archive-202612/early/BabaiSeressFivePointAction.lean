import BabaiSeressMarkedKernels
import BabaiSeressPeriodCover
import BabaiSeressBlockDiameter

/-!
# 任意生成集上的五点标记与局部消去

五个标记点的全部偶置换都可以用长度至多 `n^5` 的词提升。若若干个
区域分别有短词在其全部子群平移上恒等，但在标记上非恒等，则可以同时
消去这些区域。各区域使用的幂指数只需分别有上界。
-/

namespace BabaiSeressFivePointAction

open Equiv Equiv.Perm Finset BabaiSeressMarkedKernels BabaiSeressDiameterTransfer
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Alt (X : Type*) [Fintype X] [DecidableEq X] := alternatingGroup X

def marked (v : Fin 5 ↪ X) : Subgroup (Alt X × Mark) where
  carrier := {p | ∀ i, (p.1 : Perm X) (v i)=v ((p.2 : Perm (Fin 5)) i)}
  one_mem' _ := rfl
  mul_mem' := by
    intro a b ha hb i
    change (a.1 : Perm X) ((b.1 : Perm X) (v i))=_
    rw [hb,ha]
    rfl
  inv_mem' := by
    intro a ha i
    apply (a.1 : Perm X).injective
    change (a.1 : Perm X) ((a.1 : Perm X).symm (v i))=(a.1 : Perm X) (v ((a.2 : Perm (Fin 5)).symm i))
    rw [Equiv.apply_symm_apply,ha,Equiv.apply_symm_apply]

def action (v : Fin 5 ↪ X) : marked v →* Alt X := (MonoidHom.fst ..).comp (marked v).subtype
def label (v : Fin 5 ↪ X) : marked v →* Mark := (MonoidHom.snd ..).comp (marked v).subtype

theorem faithful_label (v : Fin 5 ↪ X) {w : marked v} (trivial : action v w=1) : label v w=1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply v.injective
  have h := w.property i
  change ((action v w : Alt X) : Perm X) (v i)=v ((label v w : Perm (Fin 5)) i) at h
  rw [trivial] at h
  exact h.symm

theorem marked_lifts {S : Set (Alt X)} (gen : Subgroup.closure S=⊤) (room : 7≤Fintype.card X)
    (v : Fin 5 ↪ X) (a : Mark) :
    ∃ h : marked v, label v h=a ∧ Short S (Fintype.card X^5) (action v h) := by
  let target := (a : Perm (Fin 5)).toEmbedding.trans v
  obtain ⟨u,hu⟩ := BabaiSeressMatchingAverage.tuple_transporter (by simpa using room) v target
  obtain ⟨g,gc,hit⟩ := BabaiSeressPeriodCover.short_prescribed_action gen v u
  exact ⟨⟨(g,a),fun i => (hit i).trans (DFunLike.congr_fun hu i)⟩,rfl,gc⟩

/-- Select one original word for each of the sixty marked actions.
Every derived subgroup of the group they generate still has a word acting
nontrivially on the prescribed five points, with the displayed length. -/
theorem derived_words_for_any_generators {S : Set (Alt X)} (gen : Subgroup.closure S=⊤)
    (room : 7≤Fintype.card X) (v : Fin 5 ↪ X) :
    ∃ t : Mark → marked v,
      (∀ a, label v (t a)=a ∧ Short S (Fintype.card X^5) (action v (t a))) ∧
      ∀ d : ℕ, ∃ w ∈ derivedSeries (Subgroup.closure (Set.range t)) d,
        label v w.val≠1 ∧ Short S (3*(4^d)*Fintype.card X^5) (action v w.val) := by
  classical
  choose t ht using marked_lifts gen room v
  refine ⟨t,ht,fun d => ?_⟩
  let J := Subgroup.closure (Set.range t)
  let act := (action v).comp J.subtype
  let phi := (label v).comp J.subtype
  have lifts (a : Mark) : ∃ h : J, phi h=a ∧ Short S (Fintype.card X^5) (act h) :=
    ⟨⟨t a,Subgroup.subset_closure (Set.mem_range_self _)⟩,ht a⟩
  have : Nontrivial Mark := alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨a,an⟩ := exists_ne (1 : Mark)
  obtain ⟨h,ha,hc⟩ := lifts a
  obtain ⟨w,wm,wn,wc⟩ := derived_witness act phi lifts (ha ▸ an) hc d
  exact ⟨w,wm,wn,short_mono (le_of_eq (by ring)) wc⟩

variable {H : Type*} [Group H] {S : Set (Alt X)}

private def fixes (act : H →* Alt X) (B : Finset X) : Subgroup H :=
  ⨅ x : B, (MulAction.stabilizer (Alt X) x.val).comap act

private theorem fixes_iff (act : H →* Alt X) (B : Finset X) (w : H) :
    w∈fixes act B ↔ ∀ x ∈ B, (act w : Perm X) x=x := by
  rw [fixes,Subgroup.mem_iInf]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x.val x.property⟩

/-- The sets can overlap. For each set its own witness must fix all its
translates by `H`, so the corresponding pointwise kernel is normal. -/
theorem quarter_of_regions (act : H →* Alt X) (mark : H →* Mark)
    (faith : ∀ z, act z=1 → mark z=1) {D L m : ℕ} (pos : 0 < m)
    (lifts : ∀ a, ∃ h : H, mark h=a ∧ Short S D (act h))
    (B : Fin m → Finset X)
    (covered : 4*(univ.filter (fun x => ∀ i, x∉B i)).card≤Fintype.card X)
    (each : ∀ i, ∃ w : H, mark w≠1 ∧ Short S L (act w) ∧
      ∀ (h : H) x, x∈B i → (act w : Perm X) ((act h : Perm X) x)=(act h : Perm X) x) :
    ∃ z : Alt X, z≠1 ∧ Short S (4*m^2*(L+2*D)) z ∧ 4*(z : Perm X).support.card≤Fintype.card X := by
  let N (i : Fin m) := (fixes act (B i)).normalCore
  have localWord (i) : ∃ w ∈ N i, mark w≠1 ∧ Short S L (act w) := by
    obtain ⟨w,wn,wc,wf⟩ := each i
    refine ⟨w,fun h => (fixes_iff ..).mpr (fun x hx => ?_),wn,wc⟩
    have e := congrArg (fun y => (act h : Perm X) y) (wf h⁻¹ x hx)
    rw [map_inv,Subgroup.coe_inv] at e
    simpa only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,mul_apply] using
      e.trans ((act h : Perm X).apply_symm_apply x)
  obtain ⟨w,wm,wn,wc⟩ := intersect_kernels act mark pos lifts N localWord
  refine ⟨act w,fun eq => wn (faith _ eq),wc,?_⟩
  apply (Nat.mul_le_mul_left 4 (card_le_card ?_)).trans covered
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => mem_support.mp hx ?_⟩
  exact (fixes_iff ..).mp ((fixes act (B i)).normalCore_le (wm i)) x hi

/-- A different exponent may be used on each region. The common length
depends on the largest allowed exponent and on the number of regions. -/
theorem quarter_of_orbit_periods (act : H →* Alt X) (mark : H →* Mark)
    (faith : ∀ z, act z=1 → mark z=1) {D K R m : ℕ} (pos : 0 < m)
    (lifts : ∀ a, ∃ h : H, mark h=a ∧ Short S D (act h))
    (w : H) (wc : Short S K (act w)) (B : Fin m → Finset X) (e : Fin m → ℕ)
    (exp : ∀ i, e i≤R ∧ ¬ orderOf (mark w) ∣ e i)
    (covered : 4*(univ.filter (fun x => ∀ i, x∉B i)).card≤Fintype.card X)
    (period : ∀ i (h : H) x, x∈B i →
      Function.minimalPeriod (act w : Perm X) ((act h : Perm X) x) ∣ e i) :
    ∃ z : Alt X, z≠1 ∧ Short S (4*m^2*(K*R+2*D)) z ∧ 4*(z : Perm X).support.card≤Fintype.card X := by
  apply quarter_of_regions act mark faith pos lifts B covered
  intro i
  have powcost (j : ℕ) : Short S (K*j) (act w^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa [pow_succ,Nat.mul_succ] using short_mul ih wc
  refine ⟨w^(e i),fun eq => (exp i).2 (orderOf_dvd_of_pow_eq_one (by simpa only [map_pow] using eq)),
    by rw [map_pow]; exact short_mono (Nat.mul_le_mul_left _ (exp i).1) (powcost _),?_⟩
  intro h x hx
  rw [map_pow,Subgroup.coe_pow,Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (period i h x hx)

/-- A soluble restriction on most points suffices whenever its derived depth
and the cost of the five-point lifts obey the displayed polynomial budget. -/
theorem uniform_diameter_of_derived_action (P : ℕ) : ∃ C : ℕ,
    ∀ (X : Type*) [Fintype X] [DecidableEq X] (S : Set (Alt X)), Subgroup.closure S=⊤ →
    0<Fintype.card X → ∀ (H Q : Type*) [Group H] [Group Q] (act : H →* Alt X)
    (mark : H →* Mark) (model : H →* Q) (D d : ℕ) (A : Finset X),
    (∀ w, act w=1 → mark w=1) → (∀ a, ∃ h : H, mark h=a ∧ Short S D (act h)) →
    derivedSeries Q d=⊥ → (∀ w, model w=1 → ∀ x ∈ A, (act w : Perm X) x=x) →
    4*Aᶜ.card≤Fintype.card X → 3*4^d*D≤Fintype.card X^P →
    (BabaiSeressConjectures.cayleyGraph S).diam≤Fintype.card X^C := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter P
  refine ⟨C,?_⟩
  intro X _ _ S gen pos H Q _ _ act mark model D d A faith lifts derived fixes cover budget
  have : Nontrivial Mark := alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨a,ne⟩ := exists_ne (1 : Mark)
  obtain ⟨h,eq,hc⟩ := lifts a
  obtain ⟨w,wm,wn,wc⟩ := derived_witness act mark lifts (eq ▸ ne) hc d
  have kill := map_derivedSeries_le_derivedSeries model d (Subgroup.mem_map_of_mem model wm)
  rw [derived,Subgroup.mem_bot] at kill
  apply finish X S gen pos (act w) (fun e => wn (faith _ e)) (short_mono
    ((le_of_eq (by ring : 4^d*(D+2*D)=3*4^d*D)).trans budget) wc)
  left
  refine (Nat.mul_le_mul_left 4 (card_le_card ?_)).trans cover
  intro x hx
  exact mem_compl.mpr (fun inA => mem_support.mp hx (fixes _ kill x inA))

end BabaiSeressFivePointAction

#print axioms BabaiSeressFivePointAction.marked_lifts
#print axioms BabaiSeressFivePointAction.derived_words_for_any_generators
#print axioms BabaiSeressFivePointAction.quarter_of_regions
#print axioms BabaiSeressFivePointAction.quarter_of_orbit_periods
#print axioms BabaiSeressFivePointAction.uniform_diameter_of_derived_action
