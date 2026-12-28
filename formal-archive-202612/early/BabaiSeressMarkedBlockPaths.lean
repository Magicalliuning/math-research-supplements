import BabaiSeressNestedKernels
import BabaiSeressSolvableStabilizers

/-! # A small-support word from the paths of a block tree -/

namespace BabaiSeressMarkedBlockPaths

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressMarkedKernels
  BabaiSeressFivePointAction BabaiSeressNonabelianDiscrepancies BabaiSeressNestedKernels
  BabaiSeressSolvableStabilizers
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}
  {v : Fin 5 ↪ X} {d : Alt X} {b : Mark} {k : ℕ}

/-- Each chosen tail tuple only has to detect the tests on its own path.
For a regular block tree the product of the branching degrees counts leaves. -/
theorem support_of_path_models (F : ∀ t : Mark, Certificate S v d b t k)
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) {sizes : List ℕ}
    (tree : KernelTree (sampleGroup F dp four) sizes) (r : ℕ) (B : Finset X)
    (fixes : ∀ w∈tree.target, ∀ z∈B, (action v w.val).val z=z)
    (localModels : ∀ p∈tree.paths, ∃ (x : Fin k → Tail v) (Q : Type*) (_ : Group Q)
      (f : fixesTuple (sampleGroup F dp four) x →* Q), derivedSeries Q r=⊥ ∧
        f.ker.map (fixesTuple (sampleGroup F dp four) x).subtype ≤ p.1 ⊓ p.2) :
    ∃ z : Alt X, z≠1 ∧
      Short S (sizes.prod^3*(4^r*(letterCost (Fintype.card X) k*59))) z ∧
      z.val.support ⊆ Bᶜ := by
  classical
  let H := sampleGroup F dp four
  let act := (action v).comp H.subtype
  let mark := (label v).comp H.subtype
  obtain ⟨w,_,wm,wa,wc⟩ := tree_word_of_path_models (S := S) act mark
    (L := letterCost (Fintype.card X) k*59) (r := r) tree ⊤ (by
      apply tree.ready_of_paths
      intro p hp
      obtain ⟨x,Q,inst,f,depth,kernel⟩ := localModels p hp
      let : Group Q := inst
      refine ⟨fixesTuple H x,Q,inst,f,depth,by simpa only [top_inf_eq] using kernel,?_⟩
      intro a _
      obtain ⟨u,um,ua,uc,uf⟩ := lifts_fixing_tuple F dp four dc gen x a
      exact ⟨⟨⟨u,um⟩,funext uf⟩,ua,uc⟩) cycle (IsConj.refl _)
  refine ⟨act w,fun eq => ?_,wc,?_⟩
  · have trivial := faithful_label v (w := w.val) eq
    have bad : cycle=1 := wa.symm.trans trivial
    have sup := cycle_is_three.card_support
    simp [bad] at sup
  · intro z hz
    exact mem_compl.mpr (fun inside => mem_support.mp hz (fixes w wm z inside))

/-- Different levels of a path may use entirely different test tuples. The
tuple length is fixed independently of the number of levels. -/
theorem support_of_path_tests (F : ∀ t : Mark, Certificate S v d b t k)
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) {sizes : List ℕ} {r : ℕ}
    (pos : 0 < r) (tree : KernelTree (sampleGroup F dp four) sizes) (B : Finset X)
    (fixes : ∀ w∈tree.target, ∀ z∈B, (action v w.val).val z=z)
    (tests : ∀ p∈tree.paths, ∃ (U : Subgroup (sampleGroup F dp four)) (K : Fin r → Subgroup U),
      (∀ i, (K i).Normal) ∧ (⨅ i, K i).map U.subtype ≤ p.1 ⊓ p.2 ∧
      ∀ i, ∃ x : Fin k → Tail v, fixesTuple (sampleGroup F dp four) x ≤ (K i).map U.subtype) :
    ∃ z : Alt X, z≠1 ∧
      Short S (sizes.prod^3*(r^3*(letterCost (Fintype.card X) k*59))) z ∧
      z.val.support ⊆ Bᶜ := by
  let H := sampleGroup F dp four
  let act := (action v).comp H.subtype
  let mark := (label v).comp H.subtype
  obtain ⟨w,_,wm,wa,wc⟩ := tree_word_of_path_kernels (S := S) act mark
    (L := letterCost (Fintype.card X) k*59) pos tree ⊤ (by
      apply tree.ready_of_paths
      intro p hp
      obtain ⟨U,K,norm,guard,which⟩ := tests p hp
      refine ⟨U,K,norm,by simpa only [top_inf_eq] using guard,?_⟩
      intro i a _
      obtain ⟨x,test⟩ := which i
      obtain ⟨z,zm,za,zc,zf⟩ := lifts_fixing_tuple F dp four dc gen x a
      have inside : (⟨z,zm⟩ : H) ∈ fixesTuple H x := funext zf
      obtain ⟨u,um,same⟩ := test inside
      refine ⟨u,um,?_,?_⟩
      · change mark (U.subtype u)=a
        rw [same]
        exact za
      · change Short S _ (act (U.subtype u))
        rw [same]
        exact zc) cycle (IsConj.refl _)
  refine ⟨act w,fun eq => ?_,wc,?_⟩
  · have trivial := faithful_label v (w := w.val) eq
    have bad : cycle=1 := wa.symm.trans trivial
    have sup := cycle_is_three.card_support
    simp [bad] at sup
  · intro z hz
    exact mem_compl.mpr (fun inside => mem_support.mp hz (fixes w wm z inside))

/-- One anchor is kept throughout a path. Each level uses its own `k`
additional probes. The number of levels can grow with the ambient degree. -/
theorem support_of_path_probes (F : ∀ t : Mark, Certificate S v d b t (k+1))
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) {sizes : List ℕ} {r : ℕ}
    (pos : 0 < r) (tree : KernelTree (sampleGroup F dp four) sizes) (B : Finset X)
    (fixes : ∀ w∈tree.target, ∀ z∈B, (action v w.val).val z=z)
    (probes : ∀ p∈tree.paths, ∃ (anchor : Tail v) (Q : Fin r → Type*) (_ : ∀ i, Group (Q i))
      (f : ∀ i, fixesTuple (sampleGroup F dp four) (fun _ : Fin 1 => anchor) →* Q i),
      (∀ w, (∀ i, f i w=1) → w.val ∈ p.1 ⊓ p.2) ∧
      ∀ i, ∃ y : Fin k → Tail v, ∀ w, (∀ j, (action v w.val.val).val (y j).val=(y j).val) → f i w=1) :
    ∃ z : Alt X, z≠1 ∧
      Short S (sizes.prod^3*(r^3*(letterCost (Fintype.card X) (k+1)*59))) z ∧
      z.val.support ⊆ Bᶜ := by
  apply support_of_path_tests F dp four dc gen pos tree B fixes
  intro p hp
  obtain ⟨anchor,Q,inst,f,guard,tests⟩ := probes p hp
  let : ∀ i, Group (Q i) := inst
  let H := sampleGroup F dp four
  let U := fixesTuple H (fun _ : Fin 1 => anchor)
  refine ⟨U,fun i => (f i).ker,fun i => inferInstance,?_,?_⟩
  · rintro _ ⟨w,all,rfl⟩
    exact guard w (fun i => Subgroup.mem_iInf.mp all i)
  · intro i
    obtain ⟨y,test⟩ := tests i
    let x : Fin (k+1) → Tail v := Fin.cons anchor y
    refine ⟨x,fun w hw => ?_⟩
    have fixed (j : Fin (k+1)) : (action v w.val).val (x j).val=(x j).val := congrFun hw j
    have atAnchor : (action v w.val).val anchor.val=anchor.val := fixed 0
    have wu : w∈U := funext (fun _ => atAnchor)
    refine ⟨⟨w,wu⟩,test _ (fun j => ?_),rfl⟩
    simpa only [x,Fin.cons_succ] using fixed j.succ

/-- The bound on the expanded word uses one fixed exponent when the number
of tests and the number of leaves are each at most the ambient degree. -/
theorem path_budget {n u r : ℕ} (large : 7≤n) (leaves : u≤n) (levels : r≤n) (k : ℕ) :
    u^3*(r^3*(letterCost n k*59)) ≤ n^(16+2*k) := by
  have pos : 0<n := by omega
  let E := 6+2*k
  have h6 : n^6 ≤ n^E := Nat.pow_le_pow_right pos (by dsimp [E]; omega)
  have hk : n^(5+2*k) ≤ n^E := Nat.pow_le_pow_right pos (by dsimp [E]; omega)
  have hc : letterCost n k ≤ n*n^E := calc
    _ ≤ 5*n^E + 2*n^E := Nat.add_le_add (Nat.mul_le_mul_left 5 h6) (Nat.mul_le_mul_left 2 hk)
    _ = 7*n^E := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ large
  have h59 : 59 ≤ n^3 := (by decide : 59 ≤ 7^3).trans (Nat.pow_le_pow_left large 3)
  calc
    _ ≤ n^3*(n^3*((n*n^E)*n^3)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left leaves 3)
        (Nat.mul_le_mul (Nat.pow_le_pow_left levels 3) (Nat.mul_le_mul hc h59))
    _ = _ := by dsimp only [E]; simp only [pow_add]; ring

end BabaiSeressMarkedBlockPaths
