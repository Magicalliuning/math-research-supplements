import BabaiSeressDoubleTuple
import BabaiSeressKernelOrbits

/-! # Detecting genuine five-point quotients of the tail action -/

namespace BabaiSeressQuotientDetection

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressMarkedKernels
  BabaiSeressNonabelianDiscrepancies BabaiSeressKernelOrbits
  BabaiSeressIsolatedCycles BabaiSeressExactMarker
open BabaiSeressFivePointAction
open scoped Classical

/-- A surjective homomorphism from the actual permutation group loses some
marked value after fixing two tuples. Entries in either tuple may repeat. -/
def DetectsQuotients {Y : Type*} (P : Subgroup (Perm Y)) (k : ℕ) : Prop :=
  ∀ φ : P →* Mark, Function.Surjective φ →
    ∃ (x y : Fin k → Y) (a : Mark), ∀ g : P,
      (∀ i, g.val (x i)=x i) → (∀ i, g.val (y i)=y i) → φ g ≠ a

theorem full_kernel_image {H Y : Type*} [Group H] {k : ℕ}
    (mark : H →* Mark) (onto : Function.Surjective mark) (f : H →* Perm Y)
    (lifts : ∀ (x y : Fin k → Y) (a : Mark), ∃ h : H, mark h=a ∧
      (∀ i, f h (x i)=x i) ∧ ∀ i, f h (y i)=y i)
    (detect : DetectsQuotients f.range k) : f.ker.map mark=⊤ := by
  have simple : IsSimpleGroup Mark := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have norm := f.normal_ker.map mark onto
  apply norm.eq_bot_or_eq_top.resolve_left
  intro trivial
  let q := f.rangeRestrict
  have inc : q.ker ≤ mark.ker := by
    intro h hh
    have u : h∈f.ker := congrArg Subtype.val (show q h=1 from hh)
    exact Subgroup.mem_bot.mp (trivial ▸ (Subgroup.mem_map_of_mem mark u))
  let φ := q.liftOfSurjective f.rangeRestrict_surjective ⟨mark,inc⟩
  have agrees (h : H) : φ (q h)=mark h :=
    MonoidHom.liftOfRightInverse_comp_apply ..
  have φonto : Function.Surjective φ := fun a => by
    obtain ⟨h,rfl⟩ := onto a
    exact ⟨q h,agrees h⟩
  obtain ⟨x,y,a,miss⟩ := detect φ φonto
  obtain ⟨h,hit,hx,hy⟩ := lifts x y a
  exact miss (q h) hx hy ((agrees h).trans hit)

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}
  {v : Fin 5 ↪ X} {d : Alt X} {b : Mark} {k : ℕ}

/-- The restriction to the entire complement of the five marked points. -/
noncomputable def tailAction (v : Fin 5 ↪ X) : marked v →* Perm (Rest v) where
  toFun g := (action v g).val.subtypePermOfFintype (by
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_map.mp hy
    apply hx
    refine mem_map.mpr ⟨(label v g).val.symm i,mem_univ _,(action v g).val.injective ?_⟩
    exact (g.property _).trans ((congrArg v ((label v g).val.apply_symm_apply i)).trans hi))
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem sample_contains_pure_marks [Nonempty (Rest v)]
    (F : ∀ t : Mark, Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤)
    (detect : DetectsQuotients ((tailAction v).comp (sampleGroup F dp four).subtype).range k)
    (a : Mark) : ∃ h : sampleGroup F dp four, action v h.val=pureMark v a := by
  let H := sampleGroup F dp four
  let μ := sampleLabel F dp four
  let f := (tailAction v).comp H.subtype
  have lifts (x y : Fin k → Rest v) (m : Mark) : ∃ h : H, μ h=m ∧
      (∀ i, f h (x i)=x i) ∧ ∀ i, f h (y i)=y i := by
    obtain ⟨h,hm,_,hx,hy⟩ := BabaiSeressDoubleTuple.fixes_two_tuples F dp four dc gen x y m
    exact ⟨h,hm,fun i => Subtype.ext (hx i),fun i => Subtype.ext (hy i)⟩
  let t : Fin k → Rest v := fun _ => Classical.choice ‹Nonempty (Rest v)›
  have onto : Function.Surjective μ := fun m => by
    obtain ⟨h,hm,_⟩ := lifts t t m
    exact ⟨h,hm⟩
  have image := full_kernel_image μ onto f lifts detect
  obtain ⟨h,hh,hm⟩ := (show a∈f.ker.map μ by rw [image]; trivial)
  refine ⟨h,Subtype.ext (Equiv.ext (fun x => ?_))⟩
  obtain ⟨z,rfl⟩ := (splitPins v).surjective x
  cases z with
  | inl i =>
    have pin : (pureMark v a).val (splitPins v (.inl i))=v (a.val i) := by
      change (splitPins v).permCongr (a.val.sumCongr 1) (splitPins v (.inl i))=_
      simp [splitPins]
      rfl
    exact (h.val.property i).trans ((congrArg (fun m : Mark => v (m.val i)) hm).trans pin.symm)
  | inr u =>
    have fixed := congrArg (fun p : Perm (Rest v) => (p u).val) (show f h=1 from hh)
    exact fixed.trans (pureMark_rest v a u).symm

end BabaiSeressQuotientDetection
