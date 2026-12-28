import BabaiSeressTwoInvolutions
import BabaiSeressShortAverage
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# 对合乘积的长周期与交替路计数

`Tuple s X` 将一条路上 `s` 条有向边的起点和终点分开列出，所有顶点互异。
`edges b s` 要求这 `s` 条边均来自 `b`。`links a s` 要求相邻两条边之间
由 `a` 接起来。对于 `g=a*b`，一个长周期上的起点要么给出这样一条路，
要么落在某个反射的不动点上。反射的例外起点可用互不重叠的轨道段计数。
-/

namespace BabaiSeressMatchingPaths

open Equiv Equiv.Perm Finset Function BabaiSeressTwoInvolutions
  BabaiSeressShortAverage BabaiSeressDiameterTransfer

abbrev Tuple (s : ℕ) (X : Type*) := (Fin s ⊕ Fin s) ↪ X

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def edges (b : Perm X) (s : ℕ) : Finset (Tuple s X) := by
  classical
  exact univ.filter (fun v => ∀ i, b (v (Sum.inl i)) = v (Sum.inr i))

noncomputable def links (a : Perm X) (s : ℕ) : Finset (Tuple s X) := by
  classical
  exact univ.filter (fun v => ∀ i j : Fin s, i.val+1=j.val → a (v (Sum.inr i)) = v (Sum.inl j))

theorem edges_card (b : Perm X) (s : ℕ) :
    (edges b s).card ≤ b.support.card^s := by
  classical
  have edge (v : edges b s) (i) := (mem_filter.mp v.2).2 i
  let f (v : edges b s) (i : Fin s) : b.support :=
    ⟨v.1 (Sum.inl i), mem_support.mpr (by rw [edge]; exact v.1.injective.ne (by simp))⟩
  have inj : Injective f := by
    intro v w eq
    have left (i : Fin s) : v.1 (Sum.inl i) = w.1 (Sum.inl i) := congrArg Subtype.val (congrFun eq i)
    apply Subtype.ext
    ext (i|i)
    · exact left i
    · rw [← edge, ← edge, left]
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem links_card (a : Perm X) {s : ℕ} (hs : 0 < s) :
    (links a s).card ≤ Fintype.card X ^ (s+1) := by
  classical
  let f (v : links a s) : X × (Fin s → X) :=
    (v.1 (.inl ⟨0,hs⟩), fun i => v.1 (.inr i))
  have inj : Injective f := by
    intro v w eq
    have right (i : Fin s) : v.1 (.inr i)=w.1 (.inr i) := congrFun (congrArg Prod.snd eq) i
    have link (u : links a s) := (mem_filter.mp u.2).2
    apply Subtype.ext
    ext (j|j)
    · by_cases zero : j.val=0
      · have hj : j = ⟨0,hs⟩ := Fin.ext zero
        exact hj ▸ congrArg Prod.fst eq
      · let i : Fin s := ⟨j.val-1, by omega⟩
        have e : i.val+1=j.val := by dsimp [i]; omega
        exact (link v i j e).symm.trans ((congrArg a (right i)).trans (link w i j e))
    · exact right j
  simpa [pow_succ, Nat.mul_comm] using Fintype.card_le_of_injective f inj

private def traceAt (a b : Perm X) {s : ℕ} (x : X) : Fin s ⊕ Fin s → X :=
  Sum.elim (fun i => ((a*b)^i.val) x) (fun i => b (((a*b)^i.val) x))

private noncomputable def clean (a b : Perm X) (s : ℕ) : Finset X := by
  classical
  exact univ.filter (fun x => Injective (traceAt a b (s := s) x))

private theorem clean_le_paths (a b : Perm X) {s : ℕ} (hs : 0 < s) :
    (clean a b s).card ≤ (edges b s ∩ links a s).card := by
  classical
  let f (x : clean a b s) : Tuple s X := ⟨traceAt a b x.val, (mem_filter.mp x.2).2⟩
  have ok (x : clean a b s) : f x ∈ edges b s ∩ links a s := by
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro i j e
    change a (b (((a*b)^i.val) x.val)) = ((a*b)^j.val) x.val
    rw [← mul_apply, ← mul_apply, ← pow_succ', e]
  let g (x : clean a b s) : (edges b s ∩ links a s : Finset (Tuple s X)) := ⟨f x,ok x⟩
  have inj : Injective g := by
    intro x y eq
    have hit := congrArg (fun v : (edges b s ∩ links a s : Finset (Tuple s X)) =>
      v.val (.inl ⟨0,hs⟩)) eq
    exact Subtype.ext (by simpa [g,f,traceAt] using hit)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

omit [Fintype X] [DecidableEq X] in
private theorem power_injective_on {g : Perm X} {x : X} {s : ℕ}
    (big : s ≤ minimalPeriod (g : X → X) x) :
    Injective (fun i : Fin s => (g^i.val) x) := by
  have away {i j : Fin s} (lt : i.val<j.val) (eq : (g^i.val) x=(g^j.val) x) : False := by
    let d := j.val-i.val
    have sum : i.val+d=j.val := by dsimp [d]; omega
    have fixed : (g^d) x=x := by
      apply (g^i.val).injective
      rw [← mul_apply, ← pow_add, sum]
      exact eq.symm
    rw [Equiv.Perm.coe_pow] at fixed
    have dv := isPeriodicPt_iff_minimalPeriod_dvd.mp
      (show IsPeriodicPt (g : X → X) d x from fixed)
    have bound := Nat.le_of_dvd (show 0<d by dsimp [d]; omega) dv
    have := j.isLt
    dsimp [d] at bound
    omega
  intro i j eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact (away lt eq).elim
  · exact Fin.ext e
  · exact (away gt eq.symm).elim

theorem long_periods_le_paths {a b : Perm X} (aa : a*a=1) (bb : b*b=1)
    {s B : ℕ} (hs : 0 < s) (sB : s ≤ B) :
    B * (univ.filter (fun x : X => 2*B < minimalPeriod (↑(a*b) : X → X) x)).card ≤
      B * (edges b s ∩ links a s).card + 2*s*Fintype.card X := by
  classical
  let g := a*b
  let L := univ.filter (fun x : X => 2*B < minimalPeriod (g : X → X) x)
  let r (d : ℕ) := (g^d)⁻¹*b
  let W (d : ℕ) := L.filter (fun x => r d x=x)
  have ai := mul_eq_one_iff_inv_eq.mp aa
  have bi := mul_eq_one_iff_inv_eq.mp bb
  have rev : b*g=g⁻¹*b := by simp [g, ai, bi, mul_assoc]
  have reverses (d : ℕ) : r d*g=g⁻¹*r d := by
    have h := ((Commute.self_pow g d).inv_inv).symm
    calc
      _ = (g^d)⁻¹*(g⁻¹*b) := by dsimp only [r]; rw [mul_assoc, rev]
      _ = _ := by dsimp [r]; rw [← mul_assoc, h.eq, mul_assoc]
  have single (d : ℕ) : (W d).card * B ≤ Fintype.card X :=
    separated_long_starts (reverses d) _ (fun x hx => (mem_filter.mp hx).2)
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
  have cover : L ⊆ clean a b s ∪ (range (2*s)).biUnion W := by
    intro x hx
    by_cases good : Injective (traceAt a b (s := s) x)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,good⟩)
    apply mem_union_right
    have same := power_injective_on (s := s) (g := g) (x := x)
      (by have := (mem_filter.mp hx).2; omega)
    have cross : ∃ i j : Fin s, b ((g^i.val) x) = (g^j.val) x := by
      by_contra! h
      apply good
      rintro (i|i) (j|j) eq
      · exact congrArg Sum.inl (same eq)
      · exact (h j i eq.symm).elim
      · exact (h i j eq).elim
      · exact congrArg Sum.inr (same (b.injective eq))
    obtain ⟨i,j,e⟩ := cross
    have e' : (g^i.val)⁻¹ (b x) = (g^j.val) x :=
      (congrArg (fun v : Perm X => v x) (reflect_pow rev i.val)).symm.trans e
    have bx : b x = (g^(i.val+j.val)) x := by
      rw [pow_add, mul_apply, ← e']
      exact ((g^i.val).apply_symm_apply _).symm
    refine mem_biUnion.mpr ⟨i.val+j.val, mem_range.mpr (by have := i.isLt; have := j.isLt; omega),
      mem_filter.mpr ⟨hx, ?_⟩⟩
    change (g^(i.val+j.val))⁻¹ (b x) = x
    rw [bx]; exact (g^_).symm_apply_apply _
  have bound := (card_le_card cover).trans (Finset.card_union_le ..)
  have sum : ((range (2*s)).biUnion W).card * B ≤ (2*s)*(Fintype.card X) := calc
    _ ≤ (∑ d ∈ range (2*s), (W d).card)*B := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ d ∈ range (2*s), (W d).card*B := sum_mul ..
    _ ≤ ∑ _d ∈ range (2*s), Fintype.card X := sum_le_sum (fun d _ => single d)
    _ = _ := by simp
  calc
    B*L.card ≤ B*((clean a b s).card + ((range (2*s)).biUnion W).card) := Nat.mul_le_mul_left _ bound
    _ ≤ _ := by
      rw [Nat.mul_add, Nat.mul_comm B ((range (2*s)).biUnion W).card]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (clean_le_paths a b hs)) sum

end BabaiSeressMatchingPaths

#print axioms BabaiSeressMatchingPaths.long_periods_le_paths
