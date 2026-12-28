import BabaiSeressIsolatedCycles

/-! # 从不变子集数控制同一个短词的偶循环数 -/

namespace BabaiSeressInvariantSets

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer BabaiSeressIsolatedCycles
open scoped Classical Pointwise

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- If two different unions of cycles have the same prescribed size, they are
separate fixed points of the action on subsets. -/
theorem cycle_count_le {p : Perm X} {t d : ℕ} (ht : 0<t) (hd : 0<d)
    (few : (univ.filter (fun A : Set.powersetCard X (t*d) => p • A=A)).card≤1) :
    (p.cycleFactorsFinset.filter (fun c => c.support.card=d)).card≤t := by
  classical
  by_contra! large
  obtain ⟨B,sub,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt large)
  have factor {c} (hc : c ∈ B) := (mem_filter.mp (sub hc)).1
  have deg {c} (hc : c ∈ B) := (mem_filter.mp (sub hc)).2
  have dis {c e} (hc : c ∈ B) (he : e ∈ B) (ne : c≠e) :=
    (p.cycleFactorsFinset_pairwise_disjoint (factor hc) (factor he) ne).disjoint_support
  let U (c : Perm X) := (B.erase c).biUnion support
  have count {c} (hc : c ∈ B) : (U c).card=t*d := by
    dsimp only [U]
    rw [card_biUnion (fun a ha b hb ab => dis (mem_of_mem_erase ha) (mem_of_mem_erase hb) ab)]
    calc
      _ = ∑ _a ∈ B.erase c, d := sum_congr rfl (fun a ha => deg (mem_of_mem_erase ha))
      _ = _ := by simp [card_erase_of_mem hc,size]
  let A (c : B) : Set.powersetCard X (t*d) := ⟨U c.val,count c.2⟩
  have fixed (c : B) : p • A c=A c := by
    apply Set.powersetCard.eq_iff_subset.mpr
    intro x hx
    rw [Set.powersetCard.coe_smul] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
    obtain ⟨e,he,hy⟩ := mem_biUnion.mp (show y ∈ U c.val from hy)
    apply mem_biUnion.mpr
    refine ⟨e,he,?_⟩
    change p y ∈ e.support
    rw [← (mem_cycleFactorsFinset_iff.mp (factor (mem_of_mem_erase he))).2 y hy]
    exact apply_mem_support.mpr hy
  obtain ⟨c,hc,e,he,ce⟩ := one_lt_card.mp (show 1<B.card by omega)
  have eq := card_le_one.mp few (A ⟨c,hc⟩) (mem_filter.mpr ⟨mem_univ _,fixed _⟩)
    (A ⟨e,he⟩) (mem_filter.mpr ⟨mem_univ _,fixed _⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<c.support.card by rw [deg hc]; exact hd)
  have xe : x ∈ U e := mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨ce,hc⟩,hx⟩
  have sets : U c=U e := congrArg Subtype.val eq
  have xc : x ∈ U c := sets.symm ▸ xe
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp xc
  exact disjoint_left.mp (dis (mem_of_mem_erase ha) hc (ne_of_mem_erase ha)) xa hx

/-- The four possible even lengths below ten have a combined deficit of at most
154 relative to charging ten points for each even cycle. -/
theorem even_cycles_of_twenty_four {p : Perm X}
    (few : (univ.filter (fun A : Set.powersetCard X 24 => p • A=A)).card≤1) :
    10*(p.cycleFactorsFinset.filter (fun c => Even c.support.card)).card≤Fintype.card X+154 := by
  classical
  let E := p.cycleFactorsFinset.filter (fun c => Even c.support.card)
  have charge (d a t : ℕ) (dt : t*d=24) (ht : 0<t) (hd : 0<d) :
      (∑ c ∈ E, if c.support.card=d then a else 0)≤t*a := by
    have bound := cycle_count_le (p := p) ht hd (dt ▸ few)
    have sub : E.filter (fun c => c.support.card=d) ⊆ p.cycleFactorsFinset.filter (fun c => c.support.card=d) :=
      fun c hc => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] using
      (Nat.mul_le_mul_right a ((card_le_card sub).trans bound))
  have total : (∑ c ∈ E, c.support.card)≤Fintype.card X := by
    rw [← card_biUnion (fun a ha b hb ne =>
      (p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne).disjoint_support)]
    exact card_le_univ _
  have cost (c : Perm X) (hc : c ∈ E) : 10≤c.support.card+
      (if c.support.card=2 then 8 else 0)+(if c.support.card=4 then 6 else 0)+
      (if c.support.card=6 then 4 else 0)+(if c.support.card=8 then 2 else 0) := by
    obtain ⟨cf,⟨v,hv⟩⟩ := mem_filter.mp hc
    have ne := (mem_cycleFactorsFinset_iff.mp cf).1.ne_one
    have positive := two_le_card_support_of_ne_one ne
    split_ifs <;> omega
  have all := sum_le_sum cost
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at all
  have a := charge 2 8 12 rfl (by decide) (by decide)
  have b := charge 4 6 6 rfl (by decide) (by decide)
  have c := charge 6 4 4 rfl (by decide) (by decide)
  have d := charge 8 2 3 rfl (by decide) (by decide)
  change 10*E.card≤_
  omega

/-- For a prescribed action on any fixed number of pins, the complement has a
uniform linear bound on its number of even cycles, in the very same short word. -/
theorem prescribed_few_even_cycles {P : Type*} [Fintype P]
    {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : P ↪ X) (σ : Perm P) (room : Fintype.card P+26≤Fintype.card X) :
    ∃ (g : alternatingGroup X) (p : Perm (Rest v)),
      Short S (Fintype.card X^Fintype.card P+2*Fintype.card X^(Fintype.card P+72)) g ∧
      (∀ i, g.val (v i)=v (σ i)) ∧ (∀ x : Rest v, g.val x=(p x).val) ∧
      10*(p.cycleFactorsFinset.filter (fun c => Even c.support.card)).card≤Fintype.card (Rest v)+154 := by
  obtain ⟨g,p,cost,pins,rest,few⟩ := prescribed_few_invariant_sets gen v σ 24 (by omega)
  exact ⟨g,p,cost,pins,rest,even_cycles_of_twenty_four few⟩

end BabaiSeressInvariantSets

#print axioms BabaiSeressInvariantSets.cycle_count_le

#print axioms BabaiSeressInvariantSets.prescribed_few_even_cycles
