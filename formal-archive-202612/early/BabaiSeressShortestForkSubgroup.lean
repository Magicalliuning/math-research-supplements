import BabaiSeressSemilinearWords

/-! # All shortest lifts of one prescribed cycle can generate only a high-minimum-degree subgroup -/

namespace BabaiSeressShortestForkSubgroup

open Equiv Equiv.Perm Finset BabaiSeressConjectures BabaiSeressDiameterTransfer
  BabaiSeressProjectiveLine BabaiSeressIsolatedCycles
open scoped Classical

private def marked {n : ℕ} (v : Fin 7 ↪ Fin n) : Subgroup (alternatingGroup (Fin n)) where
  carrier := {g | ∃ p : Perm (Fin 7), ∀ i, g.val (v i)=v (p i)}
  one_mem' := ⟨1,fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩; exact ⟨p*q,fun i => (congrArg a.val (hq i)).trans (hp (q i))⟩
  inv_mem' := by
    rintro g ⟨p,hp⟩; refine ⟨p⁻¹,fun i => g.val.injective ?_⟩
    change g.val (g.val.symm (v i))=g.val (v (p.symm i)); rw [apply_symm_apply,hp,apply_symm_apply]

private theorem complement_alphabet {G : Type*} [Group G] [Fintype G] (P H : Subgroup G)
    {t : G} (out : t∉P) : ∃ S : Set G, Subgroup.closure S=⊤ ∧ (cayleyGraph S).diam≤2 ∧
      (H : Set G)⊆S ∧ ∀ w∈P, Short S 1 w → w∈H := by
  let S : Set G := (H : Set G) ∪ (P : Set G)ᶜ
  have words (w : G) : w∈Subgroup.closure S ∧ Short S 2 w := by
    by_cases wp : w∈P
    · have r : t⁻¹*w∉P := fun hy => out (by simpa using P.mul_mem wp (P.inv_mem hy))
      have a : t∈S := Or.inr out
      have b : t⁻¹*w∈S := Or.inr r
      exact ⟨by simpa using (Subgroup.closure S).mul_mem (Subgroup.subset_closure a) (Subgroup.subset_closure b),by simpa using short_mul (short_generator a) (short_generator b)⟩
    · have b : w∈S := Or.inr wp
      exact ⟨Subgroup.subset_closure b,short_mono (by decide) (short_generator b)⟩
  have diam : (cayleyGraph S).ediam≤(2 : ℕ) := by
    apply SimpleGraph.ediam_le_of_edist_le; intro x y; simpa using (words (x⁻¹*y)).2 x
  refine ⟨S,top_unique (fun w _ => (words w).1),by simpa [SimpleGraph.diam] using ENat.toNat_le_toNat diam (ENat.natCast_ne_top 2),fun _ h => Or.inl h,?_⟩
  intro w wp short
  have d : (cayleyGraph S).edist 1 w≤1 := by simpa using short 1
  rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp d with adj|eq
  · rw [cayleyGraph,SimpleGraph.fromRel_adj] at adj
    have signed : w∈S ∨ w⁻¹∈S := by simpa using adj.2
    rcases signed with yes|yes
    · exact yes.resolve_right (not_not_intro wp)
    · exact H.inv_mem_iff.mp (yes.resolve_right (not_not_intro (P.inv_mem wp)))
  · exact eq ▸ H.one_mem

/-- Even taking all shortest words with the marked seven-cycle, all their products, and
all their inverses, every nonidentity result still moves at least `q^7-q` points. -/
theorem all_shortest_forks (s : ℕ) (pos : 0<s) :
    let q := 2^s
    let n := q^7+8
    ∃ (S : Set (alternatingGroup (Fin n))) (v : Fin 7 ⊕ Fin 3 ↪ Fin n)
      (w : Rest v → alternatingGroup (Fin n)),
      Subgroup.closure S=⊤ ∧ (cayleyGraph S).diam≤2 ∧ Fintype.card (Rest v)=n-10 ∧
      (∀ t, w t∈S ∧ (w t)^21=1 ∧ (∀ i, (w t).val (v (.inl i))=v (.inl (finRotate 7 i))) ∧
        (w t).val (v (.inr 0))=v (.inr 1) ∧ (w t).val (v (.inr 1))=t.val ∧
        (w t).val t.val=v (.inr 0)) ∧ (∀ t u, IsConj (w t) (w u)) ∧
      (∀ t u, t≠u → (fixedPoints (w t*w u*(w t)⁻¹*(w u)⁻¹).val).card≤9) ∧
      ∀ g ∈ Subgroup.closure {b : alternatingGroup (Fin n) | Short S 1 b ∧
        ∀ i, b.val (v (.inl i))=v (.inl (finRotate 7 i))}, g≠1 → (fixedPoints g.val).card≤q+8 := by
  obtain ⟨v,w,count,acts,conj,comm,dense⟩ := dense_fork_family s pos
  let q := 2^s
  let n := q^7+8
  let seven : Fin 7 ↪ Fin n := (⟨Sum.inl,Sum.inl_injective⟩ : Fin 7 ↪ Fin 7 ⊕ Fin 3).trans v
  let x := seven 0
  let y := v (.inr 0)
  let z := seven 1
  have outside (i : Fin 7) : seven i≠y := v.injective.ne (by simp)
  have xz : x≠z := seven.injective.ne (by decide)
  let p := swap y x*swap y z
  let t : alternatingGroup (Fin n) := ⟨p,(isThreeCycle_swap_mul_swap_same (outside 0).symm (outside 1).symm xz).mem_alternatingGroup⟩
  have notin : t∉marked seven := by
    rintro ⟨b,hb⟩
    have move : t.val x=y := by change swap y x (swap y z x)=y; rw [swap_apply_of_ne_of_ne (show x≠y from outside 0) xz,swap_apply_right]
    exact outside (b 0) ((hb 0).symm.trans move)
  let H := Subgroup.closure (Set.range w)
  obtain ⟨S,gen,diam,letters,inside⟩ := complement_alphabet (marked seven) H notin
  have sub : Subgroup.closure {b : alternatingGroup (Fin n) | Short S 1 b ∧ ∀ i, b.val (seven i)=seven (finRotate 7 i)} ≤H := by
    apply (Subgroup.closure_le _).mpr
    rintro b ⟨sh,bp⟩; exact inside b ⟨finRotate 7,bp⟩ sh
  exact ⟨S,v,w,gen,diam,count,fun i => ⟨letters (Subgroup.subset_closure (Set.mem_range_self i)),acts i⟩,conj,comm,fun g h => dense g (sub h)⟩

/-- On exactly this obstruction one additional letter suffices to implement the marked
seven-cycle with support seven. Its element lies outside the subgroup of all shortest lifts. -/
theorem two_step_escape (s : ℕ) (pos : 0<s) :
    let q := 2^s
    let n := q^7+8
    ∃ (S : Set (alternatingGroup (Fin n))) (v : Fin 7 ↪ Fin n) (z : alternatingGroup (Fin n)),
      Subgroup.closure S=⊤ ∧ (cayleyGraph S).diam≤2 ∧
      (∃ b : alternatingGroup (Fin n), Short S 1 b ∧ ∀ i, b.val (v i)=v (finRotate 7 i)) ∧
      Short S 2 z ∧ z.val.support.card=7 ∧ (∀ i, z.val (v i)=v (finRotate 7 i)) ∧
      z∉Subgroup.closure {b : alternatingGroup (Fin n) | Short S 1 b ∧ ∀ i, b.val (v i)=v (finRotate 7 i)} := by
  classical
  obtain ⟨S,pin,w,gen,diam,count,acts,_,_,dense⟩ := all_shortest_forks s pos
  let q := 2^s
  let n := q^7+8
  have big : 2≤q := Nat.one_lt_pow (by omega) (by decide)
  have excess : q+8<n-7 := by
    have a : 64≤q^6 := Nat.pow_le_pow_left big 6
    have b := Nat.mul_le_mul_left q a
    dsimp [n]; rw [pow_succ' q 6]; omega
  have nonempty : Nonempty (Rest pin) := Fintype.card_pos_iff.mp (by rw [count]; change 0<n-10; omega)
  obtain ⟨t⟩ := nonempty
  let v : Fin 7 ↪ Fin n := (⟨Sum.inl,Sum.inl_injective⟩ : Fin 7 ↪ Fin 7 ⊕ Fin 3).trans pin
  let r := (finRotate 7).viaFintypeEmbedding v
  have ev : sign r=1 := by rw [viaFintypeEmbedding_sign,sign_finRotate]; decide
  let z : alternatingGroup (Fin n) := ⟨r,mem_alternatingGroup.mpr ev⟩
  have hit (i) : z.val (v i)=v (finRotate 7 i) := viaFintypeEmbedding_apply_image _ _ _
  have support : z.val.support=univ.map v := by
    ext x; by_cases h : x∈univ.map v
    · obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact iff_of_true (Perm.mem_support.mpr (by rw [hit]; exact v.injective.ne ((by decide : ∀ i : Fin 7, finRotate 7 i≠i) i))) h
    · apply iff_of_false _ h
      have outside : x∉Set.range v := by rintro ⟨i,rfl⟩; exact h (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      exact Perm.notMem_support.mpr (viaFintypeEmbedding_apply_notMem_range _ v outside)
  have card : z.val.support.card=7 := by rw [support,card_map,card_univ,Fintype.card_fin]
  have zn : z≠1 := fun eq => by simp [eq] at card
  refine ⟨S,v,z,gen,diam,⟨w t,short_generator (acts t).1,(acts t).2.2.1⟩,BabaiSeressOrderWindow.short_of_cayley_diameter gen diam z,card,hit,?_⟩
  intro mem
  have limit := dense z mem zn
  have fixed : fixedPoints z.val=z.val.supportᶜ := by ext x; simp [fixedPoints]
  rw [fixed,card_compl,Fintype.card_fin,card] at limit
  exact excess.not_ge limit

end BabaiSeressShortestForkSubgroup

#print axioms BabaiSeressShortestForkSubgroup.all_shortest_forks
#print axioms BabaiSeressShortestForkSubgroup.two_step_escape
