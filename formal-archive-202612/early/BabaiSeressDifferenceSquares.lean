import BabaiSeressPinnedDifferences
import BabaiSeressForkCover

/-! # A nontrivial square of a difference of marked conjugates -/

namespace BabaiSeressDifferenceSquares

open Equiv Equiv.Perm Function Finset BabaiSeressDiameterTransfer BabaiSeressSquareSurgery
  BabaiSeressConjectures
open scoped Classical

/-- If differences anchored at `c` generate a nonabelian group, doubling the
conjugator radius suffices to find a difference whose square is nonidentity. -/
theorem nontrivial_square {G : Type*} [Group G] (U : Subgroup G) (c : G)
    {S : Set G} {R : ℕ} (nonabel : ¬IsMulCommutative U)
    (gen : Subgroup.closure {d : U | ∃ h : U, Short S R (h : G) ∧
      c*(d : G)=(h : G)*c*(h : G)⁻¹}=⊤) :
    ∃ h : U, Short S (2*R) (h : G) ∧ (c⁻¹*(h : G)*c*(h : G)⁻¹)^2≠1 := by
  let W : Set U := {d | ∃ h : U, Short S R (h : G) ∧ c*(d : G)=(h : G)*c*(h : G)⁻¹}
  obtain ⟨x,hx,y,hy,bad⟩ : ∃ x ∈ W, ∃ y ∈ W, x*y≠y*x := by
    by_contra! all
    have comm := Subgroup.isMulCommutative_closure all
    have inside (z : U) : z∈Subgroup.closure W := gen ▸ Subgroup.mem_top z
    apply nonabel
    exact ⟨⟨fun x y => congrArg (fun z : Subgroup.closure W => (z : U))
      (comm.is_comm.comm ⟨x,inside x⟩ ⟨y,inside y⟩)⟩⟩
  obtain ⟨h,ch,ex⟩ := hx
  obtain ⟨k,ck,ey⟩ := hy
  let delta (u : U) := c⁻¹*(u : G)*c*(u : G)⁻¹
  have ax : (x : G)=delta h := by rw [← inv_mul_cancel_left c (x : G),ex]; dsimp [delta]; group
  have ay : (y : G)=delta k := by rw [← inv_mul_cancel_left c (y : G),ey]; dsimp [delta]; group
  by_contra! none
  have every (u : U) (cu : Short S (2*R) (u : G)) : delta u*delta u=1 := by
    simpa only [sq,delta] using none u cu
  have xx : (x : G)*(x : G)=1 := ax ▸ every h (short_mono (by omega) ch)
  have yy : (y : G)*(y : G)=1 := ay ▸ every k (short_mono (by omega) ck)
  have both := every (h⁻¹*k) (by rw [two_mul]; exact short_mul (short_inv ch) ck)
  have rel : (x : G)⁻¹*(y : G)=(h : G)*delta (h⁻¹*k)*(h : G)⁻¹ := by
    rw [ax,ay]; dsimp [delta]; group
  have prod : ((x : G)⁻¹*(y : G))*((x : G)⁻¹*(y : G))=1 := by
    rw [rel]; simpa [mul_assoc] using congrArg (fun z : G => (h : G)*z*(h : G)⁻¹) both
  have ix : (x : G)⁻¹=x := inv_eq_of_mul_eq_one_right xx
  have iy : (y : G)⁻¹=y := inv_eq_of_mul_eq_one_right yy
  rw [ix] at prod
  have inv := inv_eq_of_mul_eq_one_right prod
  apply bad; apply Subtype.ext
  simpa only [Subgroup.coe_mul,mul_inv_rev,ix,iy] using inv.symm

private theorem tail_nonabel {n : ℕ} (large : 15≤n) (pin : Fin 7 ⊕ Fin 3 ↪ Fin n) :
    ¬IsMulCommutative (MulAction.stabilizer (alternatingGroup (Fin n)) pin) := by
  let R := (univ.map pin)ᶜ
  have sz : Nat.card R=n-10 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_compl,card_map,card_univ]; simp
  let e := (MulEquiv.subgroupCongr (BabaiSeressPinnedDifferences.stabilizer_range pin)).trans
    (MonoidHom.ofInjective (alternatingGroup.ofSubtype_injective (s := R))).symm
  intro comm
  have onR : IsMulCommutative (alternatingGroup R) := ⟨⟨fun x y => by
    apply e.symm.injective
    simpa only [map_mul] using comm.is_comm.comm (e.symm x) (e.symm y)⟩⟩
  have small := alternatingGroup.isMulCommutative_iff_card_le_three.mp onR
  omega

/-- On the large-diameter branch, one fixed short difference is far from
*every* permutation squaring to one. Its own square is a nonidentity word in
the original generators on both branches. -/
theorem diameter_or_far_from_involutions : ∃ C : ℕ, ∀ n : ℕ, 15≤n →
    ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
    ∀ pin : Fin 7 ⊕ Fin 3 ↪ Fin n,
    ∃ (c : alternatingGroup (Fin n)) (h : MulAction.stabilizer (alternatingGroup (Fin n)) pin),
      Odd (orderOf c) ∧ Short S (21*n^14) c ∧
      (∀ i, c.val (pin (.inl i))=pin (.inl (finRotate 7 i))) ∧
      (∀ i, c.val (pin (.inr i))=pin (.inr (finRotate 3 i))) ∧
      Subgroup.closure {d : MulAction.stabilizer (alternatingGroup (Fin n)) pin |
        ∃ u : MulAction.stabilizer (alternatingGroup (Fin n)) pin,
          Short S (2*(n^2+1)*n^10) u.val ∧ c*d.val=u.val*c*u.val⁻¹} = ⊤ ∧
      Short S (4*(n^2+1)*n^10) h.val ∧
      let d := c⁻¹*h.val*c*h.val⁻¹
      d^2≠1 ∧ Short S (n^16) (d^2) ∧
      ((cayleyGraph S).diam≤n^C ∨
        (n<4*(d.val^2).support.card ∧ ∀ t : Perm (Fin n), t*t=1 → n<8*distance t d.val)) := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} 16
  refine ⟨C,fun n large S gen pin => ?_⟩
  let a := (finRotate 7).sumCongr (finRotate 3)
  have period : a^21=1 := by
    have p : finRotate 7^21=1 := by rw [show (21:ℕ)=7*3 by decide,pow_mul,show finRotate 7^7=1 by decide,one_pow]
    have q : finRotate 3^21=1 := by rw [show (21:ℕ)=3*7 by decide,pow_mul,show finRotate 3^3=1 by decide,one_pow]
    change ((sumCongrHom _ _) (finRotate 7,finRotate 3))^21=1
    rw [←map_pow,show (finRotate 7,finRotate 3)^21=1 from Prod.ext p q,map_one]
  obtain ⟨c,odd,cc,mark,all⟩ := BabaiSeressPinnedDifferences.marked_anchor gen pin a
    (by decide : Odd 21) (by decide) period (by simpa using large)
  obtain ⟨h,hc,non⟩ := nontrivial_square _ c (tail_nonabel large pin) all
  have cost : Short S (21*n^14) c := by simpa using cc
  have hcost : Short S (4*(n^2+1)*n^10) h.val := by
    simpa [Nat.mul_assoc,← Nat.mul_assoc 2 2] using hc
  let d := c⁻¹*h.val*c*h.val⁻¹
  have dc := short_mul (short_mul (short_mul (short_inv cost) hcost) cost) (short_inv hcost)
  have power : Short S (n^16) (d^2) := by
    rw [sq]; apply short_mono _ (short_mul dc dc)
    have lo := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 10≤14)
    have mid := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 12≤14)
    have high : 116≤n^2 := by nlinarith only [Nat.mul_self_le_mul_self large]
    calc
      _ = 84*n^14+16*n^12+16*n^10 := by ring
      _ ≤ 116*n^14 := by omega
      _ ≤ n^2*n^14 := Nat.mul_le_mul_right _ high
      _ = n^16 := by ring
  refine ⟨c,h,odd,cost,fun i => mark (.inl i),fun i => mark (.inr i),by simpa using all,hcost,non,power,?_⟩
  by_cases small : 4*(d.val^2).support.card≤n
  · left
    simpa using (finish (Fin n) S gen (by simp; omega) (d^2) non
      (by simpa using power) (Or.inl (by simpa using small)))
  right; refine ⟨Nat.lt_of_not_ge small,fun t ht => ?_⟩
  have le := distance_mul t d.val t d.val
  rw [ht,←sq] at le
  simp only [distance,inv_one,one_mul] at le
  change n<8*(t⁻¹*d.val).support.card
  omega

end BabaiSeressDifferenceSquares

#print axioms BabaiSeressDifferenceSquares.nontrivial_square
#print axioms BabaiSeressDifferenceSquares.diameter_or_far_from_involutions
