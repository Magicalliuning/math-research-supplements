import BabaiSeressFivePointAction

/-!
# 最短五点提升的限制

构造直径至多二的生成集。五点标记的每个非恒等值都有唯一的一步提升。
这些提升生成的子群在其余所有点上自由作用，因而它的每个非恒等词
至多固定五个点。
-/

namespace BabaiSeressShortestLifts

open Equiv Equiv.Perm Finset BabaiSeressConjectures BabaiSeressFivePointAction
  BabaiSeressDiameterTransfer BabaiSeressMarkedKernels
open scoped Classical

private theorem outside_letters {G : Type*} [Group G] [Fintype G] (P B : Subgroup G)
    {t : G} (outside : t∉P) :
    let S : Set G := (B : Set G) ∪ (P : Set G)ᶜ
    Subgroup.closure S=⊤ ∧ (cayleyGraph S).diam≤2 ∧
      ∀ w ∈ P, Short S 1 w → w∈B := by
  let S : Set G := (B : Set G) ∪ (P : Set G)ᶜ
  have words (w : G) : w∈Subgroup.closure S ∧ Short S 2 w := by
    by_cases wp : w∈P
    · have out : t⁻¹*w∉P := by
        intro h
        apply outside
        simpa using P.mul_mem wp (P.inv_mem h)
      have lt : t∈S := Or.inr outside
      have rt : t⁻¹*w∈S := Or.inr out
      exact ⟨by simpa using (Subgroup.closure S).mul_mem (Subgroup.subset_closure lt) (Subgroup.subset_closure rt),
        by simpa using short_mul (short_generator lt) (short_generator rt)⟩
    · have ws : w∈S := Or.inr wp
      exact ⟨Subgroup.subset_closure ws,short_mono (by decide) (short_generator ws)⟩
  refine ⟨top_unique (fun w _ => (words w).1),?_,?_⟩
  · have ed : (cayleyGraph S).ediam≤(2 : ℕ) := by
      apply SimpleGraph.ediam_le_of_edist_le
      intro x y
      simpa using (words (x⁻¹*y)).2 x
    simpa [SimpleGraph.diam] using ENat.toNat_le_toNat ed (ENat.natCast_ne_top 2)
  · intro w wp wc
    have d : (cayleyGraph S).edist 1 w≤1 := by simpa using wc 1
    rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp d with adj|eq
    · rw [cayleyGraph,SimpleGraph.fromRel_adj] at adj
      have signed : w∈S ∨ w⁻¹∈S := by simpa using adj.2
      rcases signed with f|r
      · exact f.resolve_right (not_not_intro wp)
      · exact B.inv_mem_iff.mp (r.resolve_right (not_not_intro (P.inv_mem wp)))
    · exact eq ▸ B.one_mem

abbrev Domain (I : Type*) := Fin 5 ⊕ (Bool × I × Mark)
variable {I : Type*} [Fintype I] [DecidableEq I]

def pins (I : Type*) : Fin 5 ↪ Domain I := ⟨Sum.inl,Sum.inl_injective⟩

private def diagPerm (a : Mark) : Perm (Domain I) :=
  (a : Perm (Fin 5)).sumCongr (prodCongrRight fun _ : Bool =>
    (Equiv.refl I).prodCongr (Equiv.mulLeft a))

private def diagonal (I : Type*) [Fintype I] [DecidableEq I] : Mark →* Alt (Domain I) where
  toFun a := ⟨diagPerm a,by
    rw [mem_alternatingGroup,diagPerm,sign_sumCongr,mem_alternatingGroup.mp a.property,one_mul,
      sign_prodCongrRight]
    rcases Int.units_eq_one_or (sign ((Equiv.refl I).prodCongr (Equiv.mulLeft a))) with h|h <;> simp [h]⟩
  map_one' := by
    apply Subtype.ext
    ext (x|⟨b,i,r⟩)
    · rfl
    · simp [diagPerm]
  map_mul' a b := by
    apply Subtype.ext
    ext (x|⟨k,i,r⟩)
    · rfl
    · simp [diagPerm,mul_assoc]

private theorem bounded_fixed {w : Alt (Domain I)} (wm : w∈(diagonal I).range) (ne : w≠1) :
    (univ.filter (fun x => (w : Perm (Domain I)) x=x)).card≤5 := by
  obtain ⟨a,rfl⟩ := wm
  have an : a≠1 := fun e => ne (e ▸ map_one _)
  let inc := (univ : Finset (Fin 5)).map (pins I)
  have sub : univ.filter (fun x => (diagonal I a : Perm (Domain I)) x=x) ⊆ inc := by
    rintro (x|⟨k,i,r⟩) hx
    · exact mem_map.mpr ⟨x,mem_univ _,rfl⟩
    · have eq := (mem_filter.mp hx).2
      change Sum.inr (k,i,a*r)=Sum.inr (k,i,r) at eq
      have last : a*r=r := congrArg (fun t : Bool × I × Mark => t.2.2) (Sum.inr.inj eq)
      exact (an (mul_right_cancel (show a*r=1*r by simpa using last))).elim
  simpa [inc] using card_le_card sub

/-- All lifts of cost at most one agree with the same diagonal section, even
though the full Cayley graph has diameter at most two. -/
theorem shortest_sections [Nonempty I] :
    ∃ (S : Set (Alt (Domain I))) (f : Mark →* Alt (Domain I)),
      Subgroup.closure S=⊤ ∧ (cayleyGraph S).diam≤2 ∧
      (∀ a, Short S 1 (f a) ∧ ∀ i, (f a : Perm (Domain I)) (pins I i)=pins I ((a : Perm (Fin 5)) i)) ∧
      (∀ (a : Mark) (w : Alt (Domain I)), Short S 1 w →
        (∀ i, (w : Perm (Domain I)) (pins I i)=pins I ((a : Perm (Fin 5)) i)) → w=f a) ∧
      (∀ w ∈ f.range, w≠1 → (univ.filter fun x => (w : Perm (Domain I)) x=x).card≤5) := by
  classical
  let P := (action (pins I)).range
  obtain ⟨i⟩ : Nonempty I := inferInstance
  let x : Domain I := Sum.inl 0
  let y : Domain I := Sum.inr (false,i,1)
  let z : Domain I := Sum.inl 1
  let p := swap y x*swap y z
  have xy : x≠y := by simp [x,y]
  have xz : x≠z := by simp [x,z]
  have cycle : p.IsThreeCycle := isThreeCycle_swap_mul_swap_same xy.symm (by simp [y,z]) xz
  let t : Alt (Domain I) := ⟨p,cycle.mem_alternatingGroup⟩
  have outside : t∉P := by
    rintro ⟨u,hu⟩
    have eq := u.property 0
    change (action (pins I) u : Perm (Domain I)) x=Sum.inl _ at eq
    rw [hu] at eq
    have moved : (t : Perm (Domain I)) x=y := by
      simp [t,p,mul_apply,swap_apply_of_ne_of_ne xy xz]
    rw [moved] at eq
    contradiction
  let B := (diagonal I).range
  let S : Set (Alt (Domain I)) := (B : Set _) ∪ (P : Set _)ᶜ
  obtain ⟨gen,diam,inside⟩ := outside_letters P B outside
  refine ⟨S,diagonal I,gen,diam,fun a => ⟨short_generator (Or.inl ⟨a,rfl⟩),fun _ => rfl⟩,
    fun a w wc same => ?_,fun _ wm ne => bounded_fixed wm ne⟩
  have inP : w∈P := ⟨⟨(w,a),same⟩,rfl⟩
  obtain ⟨b,rfl⟩ := inside w inP wc
  have eq : b=a := Subtype.ext (Equiv.ext (fun i => Sum.inl.inj (same i)))
  rw [eq]

end BabaiSeressShortestLifts

#print axioms BabaiSeressShortestLifts.shortest_sections
