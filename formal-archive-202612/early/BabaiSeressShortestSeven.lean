import BabaiSeressPowerBarrier

/-! # The unique shortest lift of the marked seven-cycle can have dense polynomial powers -/

namespace BabaiSeressShortestSeven

open Equiv Equiv.Perm Finset Function BabaiSeressConjectures BabaiSeressDiameterTransfer
open scoped Classical

private def preserves {n : ℕ} (v : Fin 7 ↪ Fin n) : Subgroup (alternatingGroup (Fin n)) where
  carrier := {g | ∃ b : Perm (Fin 7), ∀ i, g.val (v i)=v (b i)}
  one_mem' := ⟨1,fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun i => (congrArg a.val (hq i)).trans (hp (q i))⟩
  inv_mem' := by
    rintro a ⟨p,hp⟩
    refine ⟨p⁻¹,fun i => a.val.injective ?_⟩
    change a.val (a.val.symm (v i))=a.val (v (p.symm i))
    rw [apply_symm_apply,hp,apply_symm_apply]

private theorem letters {n : ℕ} (room : 8≤n) (v : Fin 7 ↪ Fin n) (g : alternatingGroup (Fin n))
    (mark : ∀ i, g.val (v i)=v (finRotate 7 i)) :
    ∃ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ ∧ (cayleyGraph S).diam≤2 ∧
      g∈S ∧ ∀ w, Short S 1 w → (∀ i, w.val (v i)=v (finRotate 7 i)) → w=g := by
  classical
  let P := preserves v
  have missing : ¬Surjective v := fun surj => by
    have cap := Fintype.card_le_of_surjective v surj
    simp only [Fintype.card_fin] at cap; omega
  obtain ⟨y,hy⟩ := not_forall.mp missing
  have diff (i : Fin 7) : v i≠y := fun eq => hy ⟨i,eq⟩
  let x := v 0
  let z := v 1
  have xz : x≠z := v.injective.ne (by decide)
  let p := swap y x*swap y z
  have cycle : p.IsThreeCycle := isThreeCycle_swap_mul_swap_same (diff 0).symm (diff 1).symm xz
  let t : alternatingGroup (Fin n) := ⟨p,cycle.mem_alternatingGroup⟩
  have moves : t.val x=y := by
    change swap y x (swap y z x)=y
    rw [swap_apply_of_ne_of_ne (show x≠y from diff 0) xz,swap_apply_right]
  have outside : t∉P := by
    rintro ⟨a,ha⟩
    exact diff (a 0) ((ha 0).symm.trans moves)
  let S : Set (alternatingGroup (Fin n)) := {g} ∪ (P : Set _)ᶜ
  have words (w : alternatingGroup (Fin n)) : w∈Subgroup.closure S ∧ Short S 2 w := by
    by_cases inside : w∈P
    · have other : t⁻¹*w∉P := fun mem => outside (by simpa using P.mul_mem inside (P.inv_mem mem))
      have l : t∈S := Or.inr outside
      have r : t⁻¹*w∈S := Or.inr other
      exact ⟨by simpa using (Subgroup.closure S).mul_mem (Subgroup.subset_closure l) (Subgroup.subset_closure r),
        by simpa using short_mul (short_generator l) (short_generator r)⟩
    · have letter : w∈S := Or.inr inside
      exact ⟨Subgroup.subset_closure letter,short_mono (by decide) (short_generator letter)⟩
  have diam : (cayleyGraph S).ediam≤(2 : ℕ) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro a b
    simpa using (words (a⁻¹*b)).2 a
  refine ⟨S,top_unique (fun w _ => (words w).1), by simpa [SimpleGraph.diam] using ENat.toNat_le_toNat diam (ENat.natCast_ne_top 2), Or.inl rfl,?_⟩
  intro w short acts
  have wp : w∈P := ⟨finRotate 7,acts⟩
  have lengthOne : (cayleyGraph S).edist 1 w≤1 := by simpa using short 1
  rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp lengthOne with adj|eq
  · rw [cayleyGraph,SimpleGraph.fromRel_adj] at adj
    have signed : w∈S ∨ w⁻¹∈S := by simpa using adj.2
    rcases signed with yes|yes
    · exact yes.resolve_right (not_not_intro wp)
    · have inv : w⁻¹=g := yes.resolve_right (not_not_intro (P.inv_mem wp))
      have a := acts 0
      have b := mark (finRotate 7 0)
      have impossible : v 0=v (finRotate 7 (finRotate 7 0)) := calc
        _ = g.val (w.val (v 0)) := by rw [←inv]; exact (w.val.symm_apply_apply _).symm
        _ = _ := (congrArg g.val a).trans b
      exact ((by decide : (0:Fin 7)≠finRotate 7 (finRotate 7 0)) (v.injective impossible)).elim
  · have same := acts 0
    rw [←eq] at same
    exact ((by decide : (0:Fin 7)≠finRotate 7 0) (v.injective same)).elim

/-- These examples have diameter at most two and a unique one-step word acting on the pins
as prescribed. Its polynomial powers fix a uniformly arbitrarily small fraction of the degree. -/
theorem shortest_lift_obstruction (D N F : ℕ) :
    ∃ n : ℕ, max N 400≤n ∧ ∃ (S : Set (alternatingGroup (Fin n))) (g : alternatingGroup (Fin n))
      (v : Fin 7 ↪ Fin n), Subgroup.closure S=⊤ ∧ (cayleyGraph S).diam≤2 ∧ g∈S ∧
      Odd (orderOf g) ∧ (∀ i, g.val (v i)=v (finRotate 7 i)) ∧
      (∀ w, Short S 1 w → (∀ i, w.val (v i)=v (finRotate 7 i)) → w=g) ∧
      ∀ e : ℕ, 0<e → e≤255*n^D → F*(n-(g.val^e).support.card)≤n := by
  obtain ⟨n,big,g,odd,⟨v,pin⟩,few⟩ := BabaiSeressPowerBarrier.polynomial_powers_few_fixed D (max N 400) F
  obtain ⟨S,gen,diam,member,unique⟩ := letters (by omega) v g pin
  exact ⟨n,big,S,g,v,gen,diam,member,odd,pin,unique,few⟩

end BabaiSeressShortestSeven

#print axioms BabaiSeressShortestSeven.shortest_lift_obstruction
