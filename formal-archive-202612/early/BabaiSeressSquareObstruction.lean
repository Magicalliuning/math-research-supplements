import BabaiSeressSquareTransport

/-! # 平方近似共轭对共轭元的幂所施加的限制 -/

namespace BabaiSeressSquareObstruction

open Equiv Equiv.Perm Finset Function BabaiSeressInvariantSets BabaiSeressIsolatedCycles
  BabaiSeressMarkedSquare BabaiSeressSquareSurgery BabaiSeressDiameterTransfer
open scoped Classical Pointwise

variable {X : Type*} [Fintype X] [DecidableEq X]

private def fixed (p : Perm X) := univ.filter (fun x => p x=x)

private theorem few_fixed {p : Perm X} {k : ℕ} (pos : 0<k)
    (few : (univ.filter (fun A : Set.powersetCard X k => p • A=A)).card≤1) : (fixed p).card≤k := by
  classical
  by_contra! more
  obtain ⟨B,sub,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt more)
  let A (x : B) : Set.powersetCard X k := ⟨B.erase x.val,by simp [card_erase_of_mem x.2,size]⟩
  have hit (x : B) : p • A x=A x := by
    apply Set.powersetCard.eq_iff_subset.mpr
    intro y hy
    rw [Set.powersetCard.coe_smul] at hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_smul_finset.mp hy
    change p z ∈ B.erase x.val
    have eq := (mem_filter.mp (sub (mem_of_mem_erase hz))).2
    rwa [eq]
  obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp (show 1<B.card by omega)
  have eq := card_le_one.mp few (A ⟨x,hx⟩) (mem_filter.mpr ⟨mem_univ _,hit _⟩)
    (A ⟨y,hy⟩) (mem_filter.mpr ⟨mem_univ _,hit _⟩)
  have erase : B.erase x=B.erase y := congrArg Subtype.val eq
  exact notMem_erase x B (erase.symm ▸ mem_erase.mpr ⟨diff,hx⟩)

theorem cube_support_of_few_sets {p : Perm X}
    (few : (univ.filter (fun A : Set.powersetCard X 24 => p • A=A)).card≤1) :
    Fintype.card X≤(p^3).support.card+48 := by
  classical
  let C := p.cycleFactorsFinset.filter (fun c => c.support.card=3)
  have small : C.card≤8 := cycle_count_le (p := p) (by decide : 0<8) (by decide : 0<3) few
  have sub : fixed (p^3) ⊆ fixed p ∪ C.biUnion support := by
    intro x hx
    by_cases px : p x=x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,px⟩)
    · let c := p.cycleOf x
      have inside : x ∈ c.support := mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl,mem_support.mpr px⟩
      have dvd : c.support.card ∣ 3 := ((p.isCycleOn_support_cycleOf x).pow_apply_eq inside).mp (mem_filter.mp hx).2
      have two : 2≤c.support.card := (p.isCycle_cycleOf px).two_le_card_support
      have len := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd).resolve_left (by omega)
      exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_filter.mpr
        ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr px),len⟩,inside⟩)
  have pts : (C.biUnion support).card≤24 := calc
    _ ≤ ∑ c ∈ C, c.support.card := card_biUnion_le
    _ = ∑ _c ∈ C, 3 := sum_congr rfl (fun c hc => (mem_filter.mp hc).2)
    _ ≤ 24 := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; omega
  have first := few_fixed (by decide : 0<24) few
  have counts := (card_le_card sub).trans (card_union_le ..)
  have partition : (fixed (p^3)).card+(p^3).support.card=Fintype.card X := by
    simpa only [fixed,Perm.support,card_univ] using univ.card_filter_add_card_filter_not (fun x => (p^3) x=x)
  omega

private theorem triangle (a b c : Perm X) : distance a c≤distance a b+distance b c := by
  unfold distance
  rw [show a⁻¹*c=(a⁻¹*b)*(b⁻¹*c) by group]
  exact (card_le_card (support_mul_le ..)).trans (card_union_le ..)

private theorem same_conjugation (h a b : Perm X) :
    distance (h*a*h⁻¹) (h*b*h⁻¹)=distance a b := by
  unfold distance
  rw [show (h*a*h⁻¹)⁻¹*(h*b*h⁻¹)=h*(a⁻¹*b)*h⁻¹ by group,card_support_conj]

/-- After m repetitions the Hamming error is at most (2^m-1) times the
original error. The additive form includes m=0. -/
theorem iterated_square_error (g h : Perm X) (m : ℕ) :
    distance (g^(2^m)) (h^m*g*(h^m)⁻¹)+distance (g^2) (h*g*h⁻¹)≤
      2^m*distance (g^2) (h*g*h⁻¹) := by
  let c (i : ℕ) := h^i*g*(h^i)⁻¹
  let e := distance (g^2) (h*g*h⁻¹)
  change distance (g^(2^m)) (c m)+e≤2^m*e
  induction m with
  | zero => simp [c,distance]
  | succ m ih =>
    have powErr := distance_mul (g^(2^m)) (c m) (g^(2^m)) (c m)
    have square : c m*c m=h^m*g^2*(h^m)⁻¹ := by dsimp [c]; rw [sq]; group
    have next : c (m+1)=h^m*(h*g*h⁻¹)*(h^m)⁻¹ := by dsimp [c]; rw [pow_succ]; group
    have shift : distance (c m*c m) (c (m+1))=e := by rw [square,next,same_conjugation]
    have bound := triangle (g^(2^m)*g^(2^m)) (c m*c m) (c (m+1))
    rw [shift] at bound
    rw [pow_succ 2 m,pow_mul,sq]
    have twice := Nat.mul_le_mul_left 2 ih
    rw [show 2*(2^m*e)=(2^m*2)*e by ring] at twice
    omega

/-- A sparse square of the conjugator is incompatible with a large support of
the cube of g and small Hamming error. -/
theorem conjugator_square_support (g h : Perm X) :
    (g^3).support.card≤3*distance (g^2) (h*g*h⁻¹)+2*(h^2).support.card := by
  let a := h^2
  have rep := iterated_square_error g h 2
  change distance (g^4) (a*g*a⁻¹)+distance (g^2) (h*g*h⁻¹)≤4*distance (g^2) (h*g*h⁻¹) at rep
  have shift : distance (a*g*a⁻¹) g≤a.support.card+a.support.card := by
    unfold distance
    rw [show (a*g*a⁻¹)⁻¹*g=a*(g⁻¹*a⁻¹*(g⁻¹)⁻¹) by group]
    exact ((card_le_card (support_mul_le ..)).trans (card_union_le ..)).trans_eq
      (by rw [card_support_conj,Perm.support_inv])
  have compare := triangle (g^4) (a*g*a⁻¹) g
  have cube : distance (g^4) g=(g^3).support.card := by
    unfold distance
    rw [show (g^4)⁻¹*g=(g^3)⁻¹ by group,Perm.support_inv]
  rw [cube] at compare
  change _≤_+2*a.support.card
  omega

/-- For this same short word an admissible even conjugator exists, while the
square of every admissible conjugator must move at least (n-200)/8 points. -/
theorem witness_excluding_involutions {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (large : 648≤Fintype.card X) (v : Fin 2 ↪ X) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^2+2*Fintype.card X^74) g ∧
      (∀ i, g.val (v i)=v (swap (0 : Fin 2) 1 i)) ∧ 2 ∣ orderOf g ∧
      (∃ j : alternatingGroup X, 4*((g^2)⁻¹*(j*g*j⁻¹)).val.support.card≤Fintype.card X) ∧
      ∀ h : alternatingGroup X, 4*((g^2)⁻¹*(h*g*h⁻¹)).val.support.card≤Fintype.card X →
        Fintype.card X≤8*(h^2).val.support.card+200 := by
  classical
  let σ : Perm (Fin 2) := swap 0 1
  obtain ⟨g,p,cost,pins,rest,few⟩ := prescribed_few_invariant_sets gen v σ 24 (by simp; omega)
  have rc : Fintype.card (Rest v)=Fintype.card X-2 := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ univ.map v),Fintype.card_coe,card_map,card_univ,Fintype.card_fin]
  have ord : orderOf σ=2 := IsSwap.orderOf ⟨0,1,by decide,rfl⟩
  refine ⟨g,by simpa only [Fintype.card_fin] using cost,pins,ord ▸ order_dvd_of_pins v g σ pins,?_,?_⟩
  · have count := even_cycles_of_twenty_four few
    obtain ⟨j,budget⟩ := BabaiSeressSquareTransport.factor_surgery p
    obtain ⟨h,err⟩ := lift_square_conjugator v g p j rest
    rw [rc] at count
    exact ⟨h,by omega⟩
  · intro h allowed
    have cube := cube_support_of_few_sets few
    have sub : (p^3).support.map (Embedding.subtype _) ⊆ (g.val^3).support := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      have agrees : (g.val^3) z=((p^3) z).val := by simp only [pow_succ,pow_zero,one_apply,mul_apply,rest]
      exact mem_support.mpr (fun eq => mem_support.mp hz (Subtype.ext (agrees.symm.trans eq)))
    have size := card_le_card sub
    rw [card_map] at size
    rw [rc] at cube
    have rigidity := conjugator_square_support g.val h.val
    change 4*distance (g.val^2) (h.val*g.val*h.val⁻¹)≤_ at allowed
    change _≤8*(h.val^2).support.card+200
    omega

end BabaiSeressSquareObstruction

#print axioms BabaiSeressSquareObstruction.cube_support_of_few_sets

#print axioms BabaiSeressSquareObstruction.conjugator_square_support

#print axioms BabaiSeressSquareObstruction.witness_excluding_involutions
