import BabaiSeressLayerRepair

/-! # Small support from approximately preserved period layers -/

namespace BabaiSeressLeakingPeriods

open Equiv Equiv.Perm Function Finset BabaiSeressDiameterTransfer BabaiSeressSquareSurgery
  BabaiSeressFivePointAction BabaiSeressMarkedKernels BabaiSeressConjectures BabaiSeressLayerRepair
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev comparisons (m : ℕ) := 4*m^2*(1+2*Fintype.card Mark)

/-- Powers of `d` are charged for their full length in `S`. They cause no
comparison error, even when the exponent is large. -/
theorem seed_of_crossings (v : Fin 5 ↪ X) (d h : marked v) {S : Set (Alt X)} {K R : ℕ}
    (pos : 0<R) (dc : Short S K (action v d)) (hc : Short S K (action v h))
    (gen : Subgroup.closure ({label v d,label v h} : Set Mark)=⊤)
    (r : X → ℕ) (Q : Finset ℕ) (some : Q.Nonempty)
    (legit : ∀ q ∈ Q, q≤R ∧ ¬orderOf (label v d) ∣ q)
    (stable : ∀ x, r ((action v d).val x)=r x)
    (period : ∀ x, r x∈Q → minimalPeriod ((action v d).val : X → X) x ∣ r x) :
    ∃ z : marked v, label v z≠1 ∧ action v z≠1 ∧
      Short S ((K*R)*comparisons Q.card) (action v z) ∧
      (action v z).val.support.card≤(univ.filter fun x => r x∉Q).card+
        comparisons Q.card*(crossings r (action v h).val).card := by
  classical
  let A := marked v × Perm X
  obtain ⟨b,fix,eq⟩ := repair r (action v h).val
  let u : A := (d,(action v d).val)
  let s : A := (h,b)
  let T : Set A := {t | (∃ j≤R, t=u^j) ∨ t=s}
  let J := Subgroup.closure T
  let fst : J →* marked v := (MonoidHom.fst ..).comp J.subtype
  let model : J →* Perm X := (MonoidHom.snd ..).comp J.subtype
  let f := (action v).comp fst
  let mark := (label v).comp fst
  let T' := J.subtype ⁻¹' T
  have inU (j : ℕ) (hj : j≤R) : u^j∈T := Or.inl ⟨j,hj,rfl⟩
  have inS : s∈T := Or.inr rfl
  have u1 : u∈T := by simpa using inU 1 pos
  have onto : Function.Surjective mark := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique; rw [←gen,Subgroup.closure_le]
    intro z hz
    change z=label v d ∨ z=label v h at hz
    rcases hz with rfl|rfl
    · exact ⟨⟨u,Subgroup.subset_closure u1⟩,rfl⟩
    · exact ⟨⟨s,Subgroup.subset_closure inS⟩,rfl⟩
  have power (j : ℕ) : Short S (K*j) (action v d^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa only [pow_succ,Nat.mul_succ] using short_mul ih dc
  have cost (t : J) (ht : t∈T') : Short S (K*R) (f t) := by
    change Short S _ (action v t.val.1)
    change (∃ j≤R, t.val=u^j) ∨ t.val=s at ht
    rcases ht with ⟨j,hj,eqj⟩|eqs
    · rw [eqj]; change Short S _ (action v (d^j))
      rw [map_pow]; exact short_mono (Nat.mul_le_mul_left _ hj) (power j)
    · rw [eqs]; exact short_mono (Nat.le_mul_of_pos_right _ pos) hc
  have err (t : J) (ht : t∈T') : distance (f t).val (model t)≤(crossings r (action v h).val).card := by
    change distance (action v t.val.1).val t.val.2≤_
    change (∃ j≤R, t.val=u^j) ∨ t.val=s at ht
    rcases ht with ⟨j,hj,eqj⟩|eqs
    · rw [eqj]; change distance (action v (d^j)).val ((action v d).val^j)≤_
      simp [distance,map_pow]
    · rw [eqs]; exact eq.le
  have onPow (j : ℕ) (x : X) : r (((action v d).val^j) x)=r x := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => rw [pow_succ,mul_apply,ih,stable]
  have keep (t : J) (x : X) : r (model t x)=r x := by
    have all (a : A) (mem : a∈J) : ∀ y : X, r (a.2 y)=r y := by
      induction mem using Subgroup.closure_induction with
      | mem t ht =>
        rcases ht with ⟨j,_,rfl⟩|rfl
        · exact onPow j
        · exact fix
      | one => intro y; rfl
      | mul a b _ _ ha hb => intro y; exact (ha (b.2 y)).trans (hb y)
      | inv a _ ha =>
        intro y
        change r (a.2.symm y)=r y
        simpa only [Equiv.apply_symm_apply] using (ha (a.2.symm y)).symm
    exact all t.val t.2 x
  have leaves (q : ℕ) (hq : q∈Q) : ∃ t : J, Short T' 1 t ∧ mark t≠1 ∧ ∀ x, r x=q → model t x=x := by
    let t : J := ⟨u^q,Subgroup.subset_closure (inU _ (legit _ hq).1)⟩
    refine ⟨t,short_generator (inU _ (legit _ hq).1),?_,?_⟩
    · change label v (d^q)≠1; rw [map_pow]
      exact fun trivial => (legit _ hq).2 (orderOf_dvd_of_pow_eq_one trivial)
    · intro x hx
      change ((action v d).val^q) x=x
      rw [Perm.coe_pow]; apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
      simpa only [hx] using period x (hx ▸ hq)
  obtain ⟨w,non,real,wc,_,supp⟩ := approximate_layers f model mark
    (Subgroup.closure_preimage_eq_top T) onto (fun w => faithful_label v (w := fst w))
    cost err r Q some keep leaves
  exact ⟨fst w,non,real,wc,supp⟩

theorem diameter_of_crossings (D : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 500≤n →
    ∀ S : Set (Alt (Fin n)), Subgroup.closure S=⊤ → ∀ v : Fin 5 ↪ Fin n,
    ∀ d h : marked v, Short S (n^D) (action v d) → Short S (n^D) (action v h) →
    Subgroup.closure ({label v d,label v h} : Set Mark)=⊤ →
    ∀ (r : Fin n → ℕ) (Q : Finset ℕ), Q.Nonempty → Q.card≤n →
    (∀ q ∈ Q, q≤n ∧ ¬orderOf (label v d) ∣ q) →
    (∀ x, r ((action v d).val x)=r x) →
    (∀ x, r x∈Q → minimalPeriod ((action v d).val : Fin n → Fin n) x ∣ r x) →
    4*((univ.filter fun x => r x∉Q).card+comparisons Q.card*(crossings r (action v h).val).card)≤n →
    (cayleyGraph S).diam≤n^C := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} (D+4)
  refine ⟨C,fun n large S gen v d h dc hc labels r Q some count legit preserve periods budget => ?_⟩
  obtain ⟨z,_,non,wc,small⟩ := seed_of_crossings v d h (by omega : 0<n) dc hc labels r Q some legit preserve periods
  have cardMark : Fintype.card Mark=60 := by rw [card_alternatingGroup,Fintype.card_fin]; decide
  have cp : comparisons Q.card≤n^3 := by
    change 4*Q.card^2*(1+2*Fintype.card Mark)≤_; rw [cardMark]
    calc
      _ = 484*Q.card^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left count _)
      _ = _ := by ring
  have limit : n^D*n*comparisons Q.card≤n^(D+4) :=
    (Nat.mul_le_mul_left _ cp).trans_eq (by rw [pow_add]; ring)
  simpa using (finish (Fin n) S gen (by simp; omega) _ non
    (by simpa using short_mono limit wc) (Or.inl (by simpa using (Nat.mul_le_mul_left 4 small).trans budget)))

end BabaiSeressLeakingPeriods

#print axioms BabaiSeressLeakingPeriods.seed_of_crossings
#print axioms BabaiSeressLeakingPeriods.diameter_of_crossings
