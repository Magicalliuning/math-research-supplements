import BabaiSeressAnchoredLift
import BabaiSeressOrbitQuotients

/-! # Ordered-pair transport from the single-point permutation matrices -/

namespace BabaiSeressPairAlgebra

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressConjugacyProfiles
  BabaiSeressDiscrepancySpan BabaiSeressTranslationLift
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Every orbital of `H` is preserved by the target whenever its permutation
matrix belongs to the span of permutation matrices from `H`. -/
theorem pair_in_orbit {K : Type*} [Field K] {l : ℕ} (a : Fin l → Alt X) (c : Fin l → K)
    (z : Alt X) (H : Subgroup (Alt X)) (inside : ∀ i, a i∈H)
    (mat : (∑ i, c i • graph K (a i))=graph K z) (x y : X) :
    ∃ h ∈ H, h.val x=z.val x ∧ h.val y=z.val y := by
  classical
  let R (u v : X) := ∃ h∈H, h.val x=u ∧ h.val y=v
  let F (u v : X) : K := if R u v then 1 else 0
  have trans (h : Alt X) (hh : h∈H) (u v : X) : R (h.val u) v ↔ R u (h.val.symm v) := by
    constructor
    · rintro ⟨g,hg,gx,gy⟩
      exact ⟨h⁻¹*g,H.mul_mem (H.inv_mem hh) hg,by simp [mul_apply,gx],by simp [mul_apply,gy]⟩
    · rintro ⟨g,hg,gx,gy⟩
      exact ⟨h*g,H.mul_mem hh hg,by simp [mul_apply,gx],by simp [mul_apply,gy]⟩
  have swap (q : Alt X) (u v : X) : graph K q⁻¹ (u,v)=graph K q (v,u) := by
    change (if q.val.symm u=v then _ else _)=(if q.val v=u then _ else _)
    simp only [Equiv.symm_apply_eq]
    by_cases eq : u=q.val v
    · simp [eq]
    · simp [eq,Ne.symm eq]
  have back : (∑ i, c i • graph K ((a i)⁻¹))=graph K z⁻¹ := by
    funext t
    rcases t with ⟨u,v⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,swap] using congrFun mat (v,u)
  have one : F (z.val x) (z.val y)=1 := calc
    _ = ∑ i, c i*F ((a i).val x) (z.val y) := (row_eval a c z mat (fun u => F u (z.val y)) x).symm
    _ = ∑ i, c i*F x (((a i)⁻¹).val (z.val y)) := by
      apply sum_congr rfl
      intro i _
      simp only [F,trans _ (inside i),Subgroup.coe_inv,Perm.inv_def]
    _ = F x y := by simpa using row_eval (fun i => (a i)⁻¹) c z⁻¹ back (F x) (z.val y)
    _ = 1 := if_pos ⟨1,H.one_mem,rfl,rfl⟩
  by_contra no
  exact zero_ne_one (α := K) ((if_neg no).symm.trans one)

/-- All short representatives agree on the marked points. Their pair
transporters can be chosen in their own coset and keep every mark. -/
theorem pinned_pair {K : Type*} [Field K] {l L : ℕ} {S : Set (Alt X)}
    (a : Fin l → Alt X) (c : Fin l → K) (z : Alt X) (j : Fin l) (U : Set X)
    (cost : ∀ i, Short S L (a i)) (pins : ∀ i x, x∈U → (a i).val x=z.val x)
    (mat : (∑ i, c i • graph K (a i))=graph K z) (x y : X) :
    ∃ w ∈ Subgroup.closure (Set.range a), Short S (L+(2*L)*Fintype.card X^2) w ∧
      (∀ u∈U, w.val u=z.val u) ∧ w.val x=z.val x ∧ w.val y=z.val y := by
  classical
  let b (i : Fin l) := (a j)⁻¹*a i
  let v := (a j)⁻¹*z
  have shift (g : Alt X) (t u : X) : graph K ((a j)⁻¹*g) (t,u)=graph K g (t,(a j).val u) := by
    change (if (a j).val.symm (g.val t)=u then _ else _)=(if g.val t=(a j).val u then _ else _)
    simp only [Equiv.symm_apply_eq]
  have matrix : (∑ i, c i • graph K (b i))=graph K v := by
    funext t; rcases t with ⟨p,q⟩
    simpa only [b,v,Finset.sum_apply,Pi.smul_apply,shift] using congrFun mat (p,(a j).val q)
  let H := Subgroup.closure (Set.range b)
  have mem (i) : b i∈H := Subgroup.subset_closure (Set.mem_range_self i)
  obtain ⟨h,hm,hx,hy⟩ := pair_in_orbit b c v H mem matrix x y
  let generators (i : Fin l) : H := ⟨b i,mem i⟩
  have gen : Subgroup.closure (Set.range generators)=⊤ := by
    apply top_unique
    rintro ⟨q,hq⟩
    intro topMem
    clear topMem
    change q∈Subgroup.closure (Set.range b) at hq
    induction hq using Subgroup.closure_induction with
    | mem q hq =>
      obtain ⟨i,rfl⟩ := hq
      exact Subgroup.subset_closure (Set.mem_range_self (f := generators) i)
    | one => exact Subgroup.one_mem _
    | mul a b _ _ ha hb => exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => exact Subgroup.inv_mem _ ha
  obtain ⟨w,wc,pair⟩ := short_transporter gen (x,y) (⟨h,hm⟩ : H)
  have length : Short S (2*L*Fintype.card X^2) w.val := by
    have cheap : ∀ q∈Set.range generators, Short S (2*L) (H.subtype q) := by
      rintro _ ⟨i,rfl⟩
      change Short S (2*L) ((a j)⁻¹*a i)
      simpa only [two_mul] using short_mul (short_inv (cost j)) (cost i)
    change Short S (2*L*Fintype.card X^2) (H.subtype w)
    simpa only [Fintype.card_prod,sq] using BabaiSeressOrbitQuotients.map_short_word H.subtype cheap wc
  have keeps (u : X) (hu : u∈U) : w.val.val u=u := by
    have sub : H≤MulAction.stabilizer (Alt X) u := by
      change Subgroup.closure (Set.range b)≤MulAction.stabilizer (Alt X) u
      rw [Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      change (a j).val.symm ((a i).val u)=u
      rw [pins i u hu,←pins j u hu,Equiv.symm_apply_apply]
    exact sub w.property
  let A := Subgroup.closure (Set.range a)
  have am (i) : a i∈A := Subgroup.subset_closure (Set.mem_range_self i)
  have sub : H≤A := by
    change Subgroup.closure (Set.range b)≤A
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩; exact A.mul_mem (A.inv_mem (am j)) (am i)
  refine ⟨a j*w.val,A.mul_mem (am j) (sub w.property),short_mul (cost j) length,?_,?_,?_⟩
  · intro u hu; exact (congrArg (a j).val (keeps u hu)).trans (pins j u hu)
  · exact (congrArg (a j).val ((congrArg Prod.fst pair).trans hx)).trans ((a j).val.apply_symm_apply _)
  · exact (congrArg (a j).val ((congrArg Prod.snd pair).trans hy)).trans ((a j).val.apply_symm_apply _)

/-- If fixing two tail points forces the entire tail to be fixed, the
target itself has a short expression in the original generators. -/
theorem short_of_tail_base {K : Type*} [Field K] {l L : ℕ} {S : Set (Alt X)}
    (a : Fin l → Alt X) (c : Fin l → K) (z : Alt X) (j : Fin l)
    (cost : ∀ i, Short S L (a i)) (pins : ∀ i u, u∈z.val.support → (a i).val u=z.val u)
    (mat : (∑ i, c i • graph K (a i))=graph K z) (x y : X)
    (hx : x∉z.val.support) (hy : y∉z.val.support)
    (base : ∀ w∈Subgroup.closure (Set.range a), w.val x=x → w.val y=y →
      ∀ u, u∉z.val.support → w.val u=u) :
    Short S (L+(2*L)*Fintype.card X^2) z := by
  obtain ⟨w,wm,wc,marks,wx,wy⟩ := pinned_pair a c z j (↑z.val.support) cost pins mat x y
  have tail := base w wm (wx.trans (notMem_support.mp hx)) (wy.trans (notMem_support.mp hy))
  have same : w=z := by
    apply Subtype.ext
    apply Equiv.ext
    intro u
    by_cases hu : u∈z.val.support
    · exact marks u hu
    · exact (tail u hu).trans (notMem_support.mp hu).symm
  exact same ▸ wc

end BabaiSeressPairAlgebra

#print axioms BabaiSeressPairAlgebra.pair_in_orbit
#print axioms BabaiSeressPairAlgebra.pinned_pair
#print axioms BabaiSeressPairAlgebra.short_of_tail_base
