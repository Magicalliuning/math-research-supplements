import BabaiSeressMultipleForks

/-! # Escaping polynomially many Hamming balls, or obtaining a polynomial diameter -/

namespace BabaiSeressForkCover

open Equiv Equiv.Perm Function Finset BabaiSeressIsolatedCycles BabaiSeressDiameterTransfer
  BabaiSeressSquareSurgery BabaiSeressConjectures
open scoped Classical

private theorem room_for_models (n : ℕ) (large : 400≤n) : 7*n^3<(n-14).descFactorial 4 := by
  let a := n-17
  have lower : a^4≤(n-14).descFactorial 4 := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
    have x : a≤n-14-3 := by dsimp [a]; omega
    calc
      a^4=a*(a*(a*a)) := by ring
      _ ≤ _ := by gcongr <;> dsimp [a] <;> omega
  have doubled : n≤2*a := by dsimp [a]; omega
  have cap := Nat.pow_le_pow_left doubled 3
  have rel : 7*n^3≤56*a^3 := by nlinarith only [cap]
  have gap : 56*a^3<a*a^3 := Nat.mul_lt_mul_of_pos_right (show 56<a by dsimp [a]; omega) (pow_pos (by dsimp [a]; omega) _)
  exact rel.trans_lt ((show 56*a^3<a^4 by simpa only [pow_succ' a 3] using gap).trans_le lower)

private theorem near_pair {X : Type*} [Fintype X] [DecidableEq X] (b c h : Perm X) :
    distance b c ≤ distance b h+distance c h := by
  simp only [distance_eq_card_filter]
  have sub : (univ.filter fun x => b x≠c x) ⊆ (univ.filter fun x => b x≠h x) ∪ (univ.filter fun x => c x≠h x) := by
    intro x hx
    by_cases first : b x=h x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun eq => (mem_filter.mp hx).2 (first.trans eq.symm)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,first⟩)
  exact (card_le_card sub).trans (card_union_le ..)

/-- In the large-diameter case, every pair of distinct elements of a polynomial ball
is separated in Hamming distance. -/
private theorem separation (n : ℕ) (large : 400≤n) (S : Set (alternatingGroup (Fin n)))
    {C : ℕ} (fail : ¬(cayleyGraph S).diam≤n^C)
    (finish : ∀ z : alternatingGroup (Fin n), z≠1 → Short S (n^24) z →
      4*z.val.support.card≤n → (cayleyGraph S).diam≤n^C)
    (x y : alternatingGroup (Fin n)) (ne : x≠y)
    (xc : Short S (2*n^18+21*n^23) x) (yc : Short S (2*n^18+21*n^23) y) : n<4*distance x.val y.val := by
  by_contra! close
  have a := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 18≤23)
  have cost : 2*n^18+21*n^23+(2*n^18+21*n^23)≤n^24 := calc
    _ ≤ 46*n^23 := by omega
    _ ≤ n*n^23 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' ..).symm
  exact fail (finish (x⁻¹*y) (fun eq => ne (inv_mul_eq_one.mp eq)) (short_mono cost (short_mul (short_inv xc) yc)) close)

/-- The same chosen family works for all comparisons. In the large-diameter case its
pairwise Hamming distance exceeds one quarter of the degree. -/
theorem marked_hamming_packing : ∃ C : ℕ, ∀ n : ℕ, 400≤n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S=⊤ → ∀ pin : Fin 7 ⊕ Fin 3 ↪ Fin n,
    ∃ (g : alternatingGroup (Fin n)) (w : Fin ((n-14).descFactorial 4) → alternatingGroup (Fin n)),
      Odd (orderOf g) ∧ Injective w ∧
      (∀ i, IsConj g (w i) ∧ Short S (2*n^18+21*n^23) (w i) ∧
        (∀ j, (w i).val (pin (.inl j))=pin (.inl (finRotate 7 j))) ∧
        (∀ j, (w i).val (pin (.inr j))=pin (.inr (finRotate 3 j)))) ∧
      ((cayleyGraph S).diam≤n^C ∨ ∀ i j, i≠j → n<4*distance (w i).val (w j).val) := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} 24
  refine ⟨C,fun n large S gen pin => ?_⟩
  classical
  let a := (finRotate 7).sumCongr (finRotate 3)
  have period : a^21=1 := by
    have p : finRotate 7^21=1 := by rw [show (21:ℕ)=7*3 by decide,pow_mul,show finRotate 7^7=1 by decide,one_pow]
    have q : finRotate 3^21=1 := by rw [show (21:ℕ)=3*7 by decide,pow_mul,show finRotate 3^3=1 by decide,one_pow]
    change ((sumCongrHom _ _) (finRotate 7,finRotate 3))^21=1
    rw [←map_pow,show (finRotate 7,finRotate 3)^21=1 from Prod.ext p q,map_one]
  obtain ⟨g,go,get,_⟩ := BabaiSeressMultipleForks.tuple_differences (I := Fin 4) gen pin a (by decide : Odd 21) (by decide) period (by simp; omega)
  let R := Rest pin
  have size : Fintype.card R=n-10 := by
    rw [Fintype.card_subtype_compl (fun x => x∈univ.map pin),Fintype.card_coe,card_map,card_univ]; simp
  obtain ⟨u⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin 4)≤Fintype.card R by rw [size,Fintype.card_fin]; omega)
  let Y := Rest u
  have tail : Fintype.card Y=n-14 := by
    rw [Fintype.card_subtype_compl (fun x => x∈univ.map u),Fintype.card_coe,card_map,card_univ,Fintype.card_fin,size]; omega
  let J := Fin 4 ↪ Y
  let tgt (j : J) := j.trans (Embedding.subtype _)
  have sep (j : J) (i k) : u i≠tgt j k := fun eq => (j k).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)
  choose b conj cost pins hits using fun j : J => get u (tgt j) (sep j)
  have short (j) : Short S (2*n^18+21*n^23) (b j) := by simpa using cost j
  have inject : Injective b := by
    intro j k eq; ext1 i; apply Subtype.ext; apply Subtype.ext
    exact (hits j i).symm.trans ((congrArg (fun f : alternatingGroup (Fin n) => f.val (u i)) eq).trans (hits k i))
  have sizeJ : Fintype.card J=(n-14).descFactorial 4 := by rw [Fintype.card_embedding_eq,tail,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq sizeJ).symm
  refine ⟨g,b ∘ e,go,inject.comp e.injective,fun j => ⟨conj _,short _,fun i => pins (e j) (.inl i),fun i => pins (e j) (.inr i)⟩,?_⟩
  by_cases diam : (cayleyGraph S).diam≤n^C
  · exact Or.inl diam
  right; intro i j ne
  exact separation n large S diam (fun z non sh le => by
    simpa using finish (Fin n) S gen (by simp; omega) z non (by simpa using sh) (Or.inl (by simpa using le)))
    _ _ (inject.ne (e.injective.ne ne)) (short _) (short _)

/-- One conjugacy class is chosen before the models. The models need no group structure.
The word and the models are compared as permutations of the original `n` points. -/
theorem diameter_or_escape : ∃ C : ℕ, ∀ n : ℕ, 400≤n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S=⊤ → ∀ pin : Fin 7 ⊕ Fin 3 ↪ Fin n,
    ∃ g : alternatingGroup (Fin n), Odd (orderOf g) ∧
      ((cayleyGraph S).diam≤n^C ∨ ∀ M : Finset (Perm (Fin n)), M.card≤7*n^3 →
        ∃ w : alternatingGroup (Fin n), IsConj g w ∧ Short S (2*n^18+21*n^23) w ∧
          (∀ i, w.val (pin (.inl i))=pin (.inl (finRotate 7 i))) ∧
          (∀ i, w.val (pin (.inr i))=pin (.inr (finRotate 3 i))) ∧
          ∀ h ∈ M, n<8*distance w.val h) := by
  obtain ⟨C,pack⟩ := marked_hamming_packing
  refine ⟨C,fun n large S gen pin => ?_⟩
  obtain ⟨g,w,odd,_,data,diam|apart⟩ := pack n large S gen pin
  · exact ⟨g,odd,Or.inl diam⟩
  refine ⟨g,odd,Or.inr (fun M mc => ?_)⟩
  classical
  by_cases far : ∃ i, ∀ h ∈ M, n<8*distance (w i).val h
  · obtain ⟨i,hi⟩ := far
    exact ⟨w i,(data i).1,(data i).2.1,(data i).2.2.1,(data i).2.2.2,hi⟩
  push Not at far
  choose h hm near using far
  let label (i : Fin ((n-14).descFactorial 4)) : M := ⟨h i,hm i⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simpa only [Fintype.card_coe,Fintype.card_fin] using mc.trans_lt (room_for_models n large))
  have equal : h i=h j := congrArg Subtype.val eq
  have farPair := apart i j ne
  have bound := near_pair (w i).val (w j).val (h j)
  have ei := near i; rw [equal] at ei
  have ej := near j; omega

end BabaiSeressForkCover

#print axioms BabaiSeressForkCover.marked_hamming_packing
#print axioms BabaiSeressForkCover.diameter_or_escape
