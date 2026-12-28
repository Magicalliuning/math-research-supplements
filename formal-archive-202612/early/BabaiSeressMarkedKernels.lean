import BabaiSeressBlockProjection
import BabaiSeressConjugateGrowth
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Nat.Log

/-!
# 五个指定点上的作用与多个局部核

每个局部关系都可以在五点标记上取不同的非恒等值。将两个关系合并时，只
共轭其中一个，使其标记值与另一个不交换。正规性保证交换子保留两边已
满足的关系。用平衡二叉树合并，实际展开词长对关系的数量为二次上界。
-/

namespace BabaiSeressMarkedKernels

open Equiv Equiv.Perm BabaiSeressDiameterTransfer
open scoped Classical commutatorElement

abbrev Mark := alternatingGroup (Fin 5)

private theorem break_commutation {a b : Mark} (an : a≠1) (bn : b≠1) :
    ∃ g : Mark, ¬Commute a (g*b*g⁻¹) := by
  have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  have gen := BabaiSeressConjugateGrowth.short_conjugates_generate
    (S := Set.univ) Subgroup.closure_univ bn (Nat.card Mark) (Nat.card Mark).lt_two_pow_self
  obtain ⟨r,⟨g,_,rfl⟩,esc⟩ := BabaiSeressBlockProjection.other_letter gen (by decide) a an
  exact ⟨g,esc⟩

variable {H G : Type*} [Group H] [Group G] {S : Set G}

private theorem join_words (actual : H →* G) (mark : H →* Mark) {D L : ℕ}
    (lifts : ∀ g, ∃ h : H, mark h=g ∧ Short S D (actual h))
    {u v : H} (un : mark u≠1) (vn : mark v≠1)
    (uc : Short S L (actual u)) (vc : Short S L (actual v)) :
    ∃ h : H, mark ⁅u,h*v*h⁻¹⁆≠1 ∧ Short S (4*L+4*D) (actual ⁅u,h*v*h⁻¹⁆) := by
  obtain ⟨g,esc⟩ := break_commutation un vn
  obtain ⟨h,hit,hc⟩ := lifts g
  let b := actual h*actual v*(actual h)⁻¹
  have bc : Short S (D+L+D) b := short_mul (short_mul hc vc) (short_inv hc)
  refine ⟨h,?_,?_⟩
  · intro e
    apply esc
    apply commutatorElement_eq_one_iff_commute.mp
    simpa only [map_commutatorElement,map_mul,map_inv,hit] using e
  · simp only [map_mul,map_inv,commutatorElement_def]
    exact short_mono (by omega) (short_mul (short_mul (short_mul uc bc) (short_inv uc)) (short_inv bc))

private def cost (D L : ℕ) : ℕ → ℕ
  | 0 => L
  | k+1 => 4*cost D L k+4*D

private theorem cost_bound (D L k : ℕ) : cost D L k+2*D≤4^k*(L+2*D) := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost,pow_succ]
    nlinarith only [ih]

private theorem padded_size {m : ℕ} (pos : 0 < m) : 4^(Nat.clog 2 m)≤4*m^2 := by
  have h : 2^(Nat.clog 2 m)≤2*m := by
    cases e : Nat.clog 2 m with
    | zero => simp; omega
    | succ j =>
      have prev := Nat.pow_lt_of_lt_clog (b := 2) (x := m) (y := j) (by omega)
      rw [pow_succ]; omega
  have hh := Nat.pow_le_pow_left h 2
  calc
    _ = (2^(Nat.clog 2 m))^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    _ ≤ (2*m)^2 := hh
    _ = _ := by ring

/-- At most `m` separate short relations suffice even when their marked
values differ. `actual` measures length in the original ambient generators. -/
theorem intersect_kernels (actual : H →* G) (mark : H →* Mark) {D L m : ℕ} (pos : 0 < m)
    (lifts : ∀ g, ∃ h : H, mark h=g ∧ Short S D (actual h))
    (N : Fin m → Subgroup H) [∀ i, (N i).Normal]
    (each : ∀ i, ∃ w ∈ N i, mark w≠1 ∧ Short S L (actual w)) :
    ∃ w : H, (∀ i, w ∈ N i) ∧ mark w≠1 ∧ Short S (4*m^2*(L+2*D)) (actual w) := by
  let idx (i : ℕ) : Fin m := ⟨min i (m-1),by omega⟩
  have tree (k j : ℕ) : ∃ w : H, (∀ i, j ≤ i → i < j+2^k → w∈N (idx i)) ∧
      mark w≠1 ∧ Short S (cost D L k) (actual w) := by
    induction k generalizing j with
    | zero =>
      obtain ⟨w,wm,wn,wc⟩ := each (idx j)
      exact ⟨w,fun i lo hi => (show i=j by simp at hi; omega) ▸ wm,wn,wc⟩
    | succ k ih =>
      obtain ⟨u,ul,un,uc⟩ := ih j
      obtain ⟨v,vr,vn,vc⟩ := ih (j+2^k)
      obtain ⟨h,hn,hc⟩ := join_words actual mark lifts un vn uc vc
      refine ⟨⁅u,h*v*h⁻¹⁆,fun i lo hi => ?_,hn,hc⟩
      by_cases left : i < j+2^k
      · exact Subgroup.commutator_le_left (N (idx i)) ⊤
          (Subgroup.commutator_mem_commutator (ul i lo left) (Subgroup.mem_top _))
      · have vm := vr i (by omega) (by rw [pow_succ] at hi; omega)
        have con := (inferInstance : (N (idx i)).Normal).conj_mem v vm h
        exact Subgroup.commutator_le_right ⊤ (N (idx i))
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) con)
  obtain ⟨w,wm,wn,wc⟩ := tree (Nat.clog 2 m) 0
  refine ⟨w,fun i => ?_,wn,short_mono ?_ wc⟩
  · have inRange := wm i.val (Nat.zero_le _) (by
      have := Nat.le_pow_clog (b := 2) (by decide) m
      omega)
    have eq : idx i.val=i := Fin.ext (Nat.min_eq_left (by omega))
    exact eq ▸ inRange
  · exact (Nat.le_add_right _ _).trans ((cost_bound ..).trans
      (Nat.mul_le_mul_right _ (padded_size pos)))

/-- Repeating the same construction gives a short word arbitrarily far down
the derived series, with its action on the five marked points still nontrivial. -/
theorem derived_witness (actual : H →* G) (mark : H →* Mark) {D L : ℕ}
    (lifts : ∀ g, ∃ h : H, mark h=g ∧ Short S D (actual h))
    {w : H} (ne : mark w≠1) (wc : Short S L (actual w)) (d : ℕ) :
    ∃ z ∈ derivedSeries H d, mark z≠1 ∧ Short S (4^d*(L+2*D)) (actual z) := by
  have step (k : ℕ) : ∃ z ∈ derivedSeries H k, mark z≠1 ∧ Short S (cost D L k) (actual z) := by
    induction k with
    | zero => exact ⟨w,Subgroup.mem_top _,ne,wc⟩
    | succ k ih =>
      obtain ⟨u,um,un,uc⟩ := ih
      obtain ⟨h,hn,hc⟩ := join_words actual mark lifts un un uc uc
      exact ⟨_,Subgroup.commutator_mem_commutator um ((derivedSeries_normal H k).conj_mem _ um h),hn,hc⟩
  obtain ⟨z,zm,zn,zc⟩ := step d
  exact ⟨z,zm,zn,short_mono ((Nat.le_add_right _ _).trans (cost_bound ..)) zc⟩

end BabaiSeressMarkedKernels

#print axioms BabaiSeressMarkedKernels.intersect_kernels
#print axioms BabaiSeressMarkedKernels.derived_witness
