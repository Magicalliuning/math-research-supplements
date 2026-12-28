import BabaiSeressOddGirth
import BabaiSeressKernelOrbits

/-! # Short pure elements in `A₅ × Aₘ` and the uniform diameter conjecture -/

namespace BabaiSeressPureProduct

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressMarkedKernels
  BabaiSeressOrbitQuotients BabaiSeressConjectures
open scoped Classical

abbrev A (n : ℕ) := alternatingGroup (Fin n)

/-- The generating set of the direct product need not split into generators
of the two factors. Word length is the undirected Cayley distance for that set. -/
def PureProductBound : Prop :=
  ∃ D : ℕ, ∀ m : ℕ, 395 ≤ m → ∀ T : Set (Mark × A m), Subgroup.closure T=⊤ →
    ∃ a : Mark, a≠1 ∧ Short T ((5+m)^D) (a,1)

/-- For each tuple separately every generating set already realizes every
mark in polynomial length, without any hypothesis on the tail diameter. -/
theorem short_mark_fixing_tuple {m k : ℕ} {T : Set (Mark × A m)}
    (gen : Subgroup.closure T=⊤) (x : Fin k → Fin m) (a : Mark) :
    ∃ w : Mark × A m, w.1=a ∧ (∀ j, w.2.val (x j)=x j) ∧
      Short T (60*m^k-1) w := by
  let Y := Mark × (Fin k → Fin m)
  let : MulAction (Mark × A m) Y :=
    { smul := fun w y => (w.1*y.1,w.2 • y.2)
      one_smul := fun y => Prod.ext (one_mul _) (one_smul (A m) _)
      mul_smul := fun u v y => Prod.ext (mul_assoc ..) (mul_smul ..) }
  let y : Y := (1,x)
  obtain ⟨w,wc,hit⟩ := short_transporter_pred gen y (a,1)
  change (w.1*1,w.2 • x)=(a*1,(1 : A m) • x) at hit
  have card : Fintype.card Mark=60 := by rw [card_alternatingGroup,Fintype.card_fin]; decide
  exact ⟨w,by simpa using congrArg Prod.fst hit,fun j => congrFun
    (by simpa using congrArg Prod.snd hit : w.2 • x=x) j,
    by simpa only [Y,Fintype.card_prod,card,Fintype.card_fun,Fintype.card_fin] using wc⟩

theorem pure_of_tail_diameter {Q : Type*} [Group Q] [Fintype Q] {T : Set (Mark × Q)}
    (gen : Subgroup.closure T=⊤) {R : ℕ} (diam : groupDiam Q ≤ R) :
    ∃ a : Mark, a≠1 ∧ Short T (1+119*R) (a,1) := by
  let f := MonoidHom.fst Mark Q
  let U := f.ker
  let F : Q →* Mark × Q := (1 : Q →* Mark).prod (MonoidHom.id Q)
  have cardMark : Nat.card Mark=60 := by
    rw [Nat.card_eq_fintype_card,card_alternatingGroup,Fintype.card_fin]; decide
  have idx : U.index ≤ 60 := by
    rw [show U.index=Nat.card f.range from Subgroup.index_ker f,← cardMark]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  let B := {u : U | Short T (2*U.index-1) u.val}
  have gb : Subgroup.closure B=⊤ := BabaiSeressOddGirth.short_subgroup_generators gen U
  let p := (MonoidHom.snd Mark Q).comp U.subtype
  have onto : Function.Surjective p := fun q => ⟨⟨(1,q),rfl⟩,rfl⟩
  have gp : Subgroup.closure (p '' B)=⊤ := by
    rw [← MonoidHom.map_closure,gb]
    exact Subgroup.map_top_of_surjective _ onto
  have cheap : ∀ q∈p '' B, Short T 119 (F q) := by
    rintro _ ⟨u,hu,rfl⟩
    have eq : F (p u)=u.val := Prod.ext (show u.val.1=1 from u.property).symm rfl
    rw [eq]
    exact short_mono (by omega : 2*U.index-1 ≤ 119) hu
  have : Nontrivial Mark := alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨a,an⟩ := exists_ne (1 : Mark)
  have missing : ¬ T ⊆ U := by
    intro inc
    have sub := (Subgroup.closure_le U).mpr inc
    rw [gen] at sub
    exact an (show (a,(1 : Q))∈U from sub trivial)
  obtain ⟨t,ht,nt⟩ := Set.not_subset.mp missing
  have tail := map_short_word F cheap (BabaiSeressOrderWindow.short_of_global_diameter gp diam t.2⁻¹)
  have eq : t*F t.2⁻¹=(t.1,1) := Prod.ext (mul_one _) (mul_inv_cancel _)
  exact ⟨t.1,nt,eq ▸ short_mul (short_generator ht) tail⟩

private def block {m n : ℕ} (e : (Fin 5 ⊕ Fin m) ≃ Fin n) : Mark × A m →* A n :=
  let p := (sumCongrHom (Fin 5) (Fin m)).comp ((A 5).subtype.prodMap (A m).subtype)
  let f := e.permCongrHom.toMonoidHom.comp p
  f.codRestrict _ (by
    rintro ⟨a,b⟩
    change sign (e.permCongr (a.val.sumCongr b.val))=1
    rw [sign_permCongr,sign_sumCongr,mem_alternatingGroup.mp a.property,
      mem_alternatingGroup.mp b.property,one_mul])

private theorem block_injective {m n : ℕ} (e : (Fin 5 ⊕ Fin m) ≃ Fin n) :
    Function.Injective (block e) := by
  intro u v h
  have eq := sumCongrHom_injective (e.permCongr.injective (Subtype.ext_iff.mp h))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

private theorem block_index {m n : ℕ} (e : (Fin 5 ⊕ Fin m) ≃ Fin n) (hm : 2 ≤ m) :
    (block e).range.index ≤ n^5 := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have size : 5+m=n := by simpa using Fintype.card_congr e
  have cardMark : Nat.card Mark=60 := by
    rw [Nat.card_eq_fintype_card,card_alternatingGroup,Fintype.card_fin]; decide
  have twice : 2*Nat.card (A m)=m.factorial := by
    rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin]
  have large : m.factorial ≤ Nat.card (block e).range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (block_injective e)).toEquiv,Nat.card_prod,cardMark,← twice]
    exact Nat.mul_le_mul_right _ (by decide)
  have ambient : Nat.card (A n) ≤ n.factorial := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] using
      Fintype.card_le_of_injective (A n).subtype Subtype.val_injective
  apply Nat.le_of_mul_le_mul_left _ m.factorial_pos
  calc
    _ ≤ Nat.card (block e).range*(block e).range.index := Nat.mul_le_mul_right _ large
    _ = Nat.card (A n) := (block e).range.card_mul_index
    _ ≤ n.factorial := ambient
    _ ≤ m.factorial*n^5 := by
      rw [← size,Nat.add_comm 5 m]
      simp only [Nat.factorial_succ,pow_succ,pow_zero,one_mul]
      calc
        _ = m.factorial*(m+1)*(m+2)*(m+3)*(m+4)*(m+5) := by ring
        _ ≤ m.factorial*(m+5)*(m+5)*(m+5)*(m+5)*(m+5) := by gcongr <;> omega
        _ = _ := by ring

private theorem support_block {m n : ℕ} (e : (Fin 5 ⊕ Fin m) ≃ Fin n) (a : Mark) :
    ((block e (a,1)).val).support.card ≤ 5 := by
  let v : Fin 5 ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
  have sub : ((block e (a,1)).val).support ⊆ univ.map v := by
    intro x hx
    obtain ⟨z,rfl⟩ := e.surjective x
    cases z with
    | inl i => exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    | inr j =>
      apply False.elim (mem_support.mp hx ?_)
      change e.permCongr (a.val.sumCongr 1) (e (.inr j))=e (.inr j)
      simp
  simpa only [card_map,card_univ,Fintype.card_fin] using card_le_card sub

/-- Even with a natural alternating tail, a uniform bound for extracting
a nonidentity pure mark for every generating set is equivalent to the full
upstream statement. The cutoff only changes absolute constants. -/
theorem conjecture_iff_pure_product :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔ PureProductBound := by
  constructor
  · rintro ⟨C,bound⟩
    refine ⟨C+1,fun m hm T gen => ?_⟩
    obtain ⟨a,an,ac⟩ := pure_of_tail_diameter gen (show groupDiam (A m) ≤ m^C by exact_mod_cast bound m)
    have pos := Nat.pow_pos (by omega : 0 < m) (n := C)
    refine ⟨a,an,short_mono ?_ ac⟩
    calc
      1+119*m^C ≤ 120*m^C := by omega
      _ ≤ (5+m)^C*(5+m) := by rw [Nat.mul_comm 120]; gcongr <;> omega
      _ = _ := (pow_succ ..).symm
  · rintro ⟨D,extract⟩
    apply BabaiSeressQuarterSupport.conjecture_iff_quarter_support.mpr
    refine ⟨D+6,fun n hn S gen => ?_⟩
    let m := n-5
    have eq : 5+m=n := by dsimp [m]; omega
    let e : (Fin 5 ⊕ Fin m) ≃ Fin n := finSumFinEquiv.trans (finCongr eq)
    let F := block e
    let iso := MonoidHom.ofInjective (block_injective e)
    let B := {u : F.range | Short S (2*F.range.index-1) u.val}
    have gb : Subgroup.closure B=⊤ := BabaiSeressOddGirth.short_subgroup_generators gen _
    let T := iso.symm '' B
    have gt : Subgroup.closure T=⊤ := by
      change Subgroup.closure (iso.symm.toMonoidHom '' B)=⊤
      rw [← MonoidHom.map_closure,gb]
      exact Subgroup.map_top_of_surjective _ iso.symm.surjective
    obtain ⟨a,an,ac⟩ := extract m (by dsimp [m]; omega) T gt
    have letters : ∀ t∈T, Short S (2*F.range.index-1) (F t) := by
      rintro _ ⟨u,hu,rfl⟩
      rw [show F (iso.symm u)=u.val from congrArg Subtype.val (iso.apply_symm_apply u)]
      exact hu
    have non : F (a,1)≠1 := fun id => an (congrArg Prod.fst
      (block_injective e (id.trans F.map_one.symm)))
    have cap : F.range.index ≤ n^5 := block_index e (by omega : 2 ≤ m)
    have support : (F (a,1)).val.support.card ≤ 5 := support_block e a
    refine ⟨F (a,1),non,short_mono ?_ (map_short_word F letters ac),by omega⟩
    rw [eq,pow_add]
    calc
      _ ≤ (2*n^5)*n^D := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (n*n^5)*n^D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring

end BabaiSeressPureProduct
