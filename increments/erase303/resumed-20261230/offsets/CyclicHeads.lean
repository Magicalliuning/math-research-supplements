import Size
import HeadDelay

/-!
# Periodic witnesses for almost all offsets

Liuning Peng (@Magicalliuning), with OpenAI Codex. This uses the
affine orbit from Size.lean, after @Ho2ru's periodic argument.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303.Heads
noncomputable section
open scoped Classical

variable {q : ℕ} [NeZero q]

def Ray (p : ℕ) (w : ZMod q → Fin 10) : Prop :=
  ∀ n, Late p n 0 (fun j => (w (j : ZMod q)).val)

def pool (q p : ℕ) [NeZero q] : Finset (ZMod q → Fin 10) :=
  Finset.univ.filter (Ray p)

theorem affine_recurrence (odd : Odd q) (f : ZMod q → Fin 10) :
    ∃ p : Fin 2, ∃ a b : ZMod q, Function.Surjective (fun x => a*x+b) ∧
      Ray p.val (fun x => f (a*x+b)) := by
  let P := fun (z : Fin 2 × ZMod q × ZMod q) (n : ℕ) =>
    Function.Surjective (fun x => z.2.1*x+z.2.2) ∧
      ∃ k ≥ n, cut k%2=z.1.val ∧
        ∀ j < n, D (headAt k+j) = (f (z.2.1*j+z.2.2)).val
  have h (B : ℕ) : ∃ i, ∃ k ≥ B, P i k := by
    obtain ⟨k,hk,g,⟨a,b,sur,e⟩,hit⟩ := projected (orbit_rays odd f) B B
    exact ⟨(⟨cut k%2,Nat.mod_lt _ (by decide)⟩,a,b),B,le_rfl,sur,k,hk,rfl,
      fun j hj => (hit j hj).trans (e j)⟩
  obtain ⟨⟨p,a,b⟩,frequent⟩ := fixed_color P h
  obtain ⟨_,_,sur,_⟩ := frequent 0
  refine ⟨p,a,b,sur,?_⟩
  intro n B
  obtain ⟨l,hl,_,k,hk,ph,win⟩ := frequent (n+B)
  exact ⟨k,by omega,ph,fun j hj => win j (by omega)⟩

theorem many_rays (odd : Odd q) :
    ∃ p < 2, 10^q ≤ 2*q^2*(pool q p).card := by
  let U := (Finset.univ : Finset (Fin 2 × (ZMod q → Fin 10))).filter
    (fun z => Ray z.1.val z.2)
  choose p a b spec using affine_recurrence odd
  let code : (ZMod q → Fin 10) → ↥U × ZMod q × ZMod q := fun f =>
    (⟨(p f,fun x => f (a f*x+b f)),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(spec f).2⟩⟩,a f,b f)
  have inj : Function.Injective code := by
    intro f g eq
    have ea : a f = a g := congrArg (fun z => z.2.1) eq
    have eb : b f = b g := congrArg (fun z => z.2.2) eq
    have ec : (fun x => f (a f*x+b f)) = (fun x => g (a g*x+b g)) :=
      congrArg (fun z => z.1.val.2) eq
    rw [ea,eb] at ec
    funext x
    obtain ⟨y,ey⟩ := (spec g).1 x
    change a g*y+b g=x at ey
    rw [←ey]
    exact congrFun ec y
  have count := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,ZMod.card] at count
  have sub : U ⊆ (pool q 0).image (fun w => (⟨0,by decide⟩,w)) ∪
      (pool q 1).image (fun w => (⟨1,by decide⟩,w)) := by
    rintro ⟨i,w⟩ h
    have r : Ray i.val w := (Finset.mem_filter.mp h).2
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩,rfl⟩)
  have c : U.card ≤ (pool q 0).card + (pool q 1).card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  obtain ⟨i,hi,cap⟩ : ∃ i < 2, U.card ≤ 2*(pool q i).card := by
    rcases le_total (pool q 0).card (pool q 1).card with d|d
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨0,by decide,by omega⟩
  exact ⟨i,hi,count.trans ((Nat.mul_le_mul_right (q*q) cap).trans (le_of_eq (by ring)))⟩

/-- Distinct disjoint cyclic patches. The rejected word may differ at each patch. -/
theorem exclusion_cost {r : ℕ} {ι : Type} [Fintype ι]
    (A : Finset (ZMod q → Fin 10)) (idx : ι × Fin r → ZMod q)
    (inj : Function.Injective idx) (exclude : ι → Fin r → Fin 10)
    (lost : ∀ w ∈ A, ∀ i, (fun j => w (idx (i,j))) ≠ exclude i) :
    A.card * (10^r)^Fintype.card ι ≤ 10^q * (10^r-1)^Fintype.card ι := by
  classical
  let patch := fun (w : ZMod q → Fin 10) (v : ι → Fin r → Fin 10) (x : ZMod q) =>
    if h : ∃ t, idx t=x then v h.choose.1 h.choose.2 else w x
  have read (w v i j) : patch w v (idx (i,j)) = v i j := by
    unfold patch
    rw [dif_pos (show ∃ t, idx t=idx (i,j) from ⟨_,rfl⟩)]
    have hh : ∃ t, idx t=idx (i,j) := ⟨_,rfl⟩
    rw [show hh.choose=(i,j) from inj hh.choose_spec]
  let B := fun i => (Finset.univ : Finset (Fin r → Fin 10)).erase (exclude i)
  let tag : ↥A × (ι → Fin r → Fin 10) →
      (ZMod q → Fin 10) × ((i : ι) → ↥(B i)) := fun a =>
    (patch a.1.val a.2,fun i => ⟨fun j => a.1.val (idx (i,j)),
      Finset.mem_erase.mpr ⟨lost _ a.1.property i,Finset.mem_univ _⟩⟩)
  have unique : Function.Injective tag := by
    rintro ⟨⟨w,hw⟩,v⟩ ⟨⟨u,hu⟩,z⟩ eq
    have e : patch w v=patch u z := congrArg Prod.fst eq
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext x
      change w x=u x
      by_cases h : ∃ t, idx t=x
      · obtain ⟨⟨i,j⟩,rfl⟩ := h
        exact congrArg (fun y => (y.2 i).val j) eq
      · simpa only [patch,dif_neg h] using congrFun e x
    · funext i j
      exact (read w v i j).symm.trans ((congrFun e _).trans (read u z i j))
  have size (i : ι) : Fintype.card ↥(B i) = 10^r-1 := by
    simp [B]
  have count := Fintype.card_le_of_injective tag unique
  simpa only [Fintype.card_prod,Fintype.card_coe A,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_pi,size,Finset.prod_const,Finset.card_univ] using count

end
end Suffix303.Heads
#print axioms Suffix303.Heads.many_rays
#print axioms Suffix303.Heads.exclusion_cost
