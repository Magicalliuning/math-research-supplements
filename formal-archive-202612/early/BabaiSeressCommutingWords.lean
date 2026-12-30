import BabaiSeressDiameterTransfer
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# 交换短词之间的相同取值

给出超过 `n` 个不同的两两交换置换时，其中两个在至少 `√n` 个点上取值相同。
这里对给出的置换本身计数，其差的词长至多是两个原词长度之和。

在交换群的每条轨道上，一个置换只需记录一个点的像。若轨道含 `s` 个点，
这是一列至多有 `s` 种取值的标记；两个置换标记相同时，它们在整条轨道上相同。
-/

namespace BabaiSeressCommutingWords

open Finset MulAction BabaiSeressDiameterTransfer

private theorem collisions {I Y : Type*} [Fintype I] [Fintype Y] [DecidableEq Y] (f : I → Y) :
    Fintype.card I ^ 2 ≤ Fintype.card Y *
      (∑ i : I, ∑ j : I, if f i = f j then 1 else 0) := by
  classical
  let c (y : Y) := (univ.filter fun i => f i = y).card
  have total : Fintype.card I = ∑ y, c y := Finset.card_eq_sum_card_fiberwise
    (fun _ _ => mem_univ _)
  have row (i : I) : (∑ j : I, if f i = f j then 1 else 0) = c (f i) := by
    simp only [c, Finset.card_filter]
    exact sum_congr rfl (fun j _ => if_congr eq_comm rfl rfl)
  have fibers : ∑ i, c (f i) = ∑ y, c y^2 := by
    calc
      _ = ∑ y, ∑ i ∈ univ.filter (fun i => f i = y), c (f i) :=
        (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
      _ = _ := by
        apply sum_congr rfl
        intro y _
        calc
          _ = ∑ _i ∈ univ.filter (fun i => f i = y), c y :=
            sum_congr rfl (fun _ hi => congrArg c (mem_filter.mp hi).2)
          _ = _ := by simp [← sq, c]
  simp_rw [row]
  rw [fibers, total]
  exact sq_sum_le_card_mul_sum_sq

section Labels

variable {I Q : Type*} [Fintype I] [Fintype Q] {Y : Q → Type*}
  [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]

private def agreement (f : (q : Q) → I → Y q) (i j : I) : ℕ :=
  ∑ q, if f q i = f q j then Fintype.card (Y q) else 0

private theorem agreement_bound (f : (q : Q) → I → Y q) {F : ℕ}
    (large : (∑ q, Fintype.card (Y q)) < Fintype.card I)
    (cap : ∀ i j, i ≠ j → agreement f i j ≤ F) : (∑ q, Fintype.card (Y q)) ≤ F^2 := by
  classical
  let m := Fintype.card I
  let n := ∑ q, Fintype.card (Y q)
  have width (q : Q) : Fintype.card (Y q) ≤ F := by
    have small := Finset.single_le_sum (f := fun q => Fintype.card (Y q))
      (fun _ _ => Nat.zero_le _) (mem_univ q)
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (f q) (small.trans_lt large)
    have col := Finset.single_le_sum (f := fun u => if f u i = f u j then Fintype.card (Y u) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ q)
    exact (by simpa only [eq, if_true, agreement] using col : Fintype.card (Y q) ≤ agreement f i j) |>.trans (cap i j ne)
  have row (i : I) : ∑ j, agreement f i j ≤ (m-1)*F+n := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have h := sum_le_sum (s := univ.erase i) (fun j hj => cap i j (ne_of_mem_erase hj).symm)
    have self : agreement f i i = n := by simp [agreement, n]
    simpa [self, m] using Nat.add_le_add_right h (agreement f i i)
  have col (q : Q) : m^2 ≤ ∑ i : I, ∑ j : I, if f q i = f q j then Fintype.card (Y q) else 0 := by
    have h := collisions (f q)
    simpa only [m, Finset.mul_sum, mul_ite, mul_one, mul_zero] using h
  have all : Fintype.card Q*m^2 ≤ m*((m-1)*F+n) := calc
    _ = ∑ _q : Q, m^2 := by simp
    _ ≤ ∑ q, ∑ i : I, ∑ j : I, if f q i = f q j then Fintype.card (Y q) else 0 :=
      sum_le_sum (fun q _ => col q)
    _ = ∑ i : I, ∑ j : I, agreement f i j := by
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => sum_comm)
    _ ≤ ∑ _i : I, ((m-1)*F+n) := sum_le_sum (fun i _ => row i)
    _ = _ := by simp [m]
  have hm : 0 < m := by change n < m at large; omega
  have qs : Fintype.card Q ≤ F := by
    have smaller : m*(Fintype.card Q*m) ≤ m*((m-1)*F+n) := by
      convert all using 1; ring
    have h := Nat.le_of_mul_le_mul_left smaller hm
    by_contra! hh
    have greater := Nat.mul_le_mul_right m (show F+1 ≤ Fintype.card Q by omega)
    have bound : (m-1)*F ≤ F*m := (Nat.mul_le_mul_right F (Nat.sub_le ..)).trans_eq (Nat.mul_comm ..)
    change n < m at large
    rw [Nat.add_mul, one_mul] at greater
    omega
  calc
    _ ≤ ∑ _q : Q, F := sum_le_sum (fun q _ => width q)
    _ = Fintype.card Q*F := by simp
    _ ≤ F^2 := by rw [sq]; exact Nat.mul_le_mul_right _ qs

private theorem exists_agreement (f : (q : Q) → I → Y q)
    (large : (∑ q, Fintype.card (Y q)) < Fintype.card I)
    (hn : 0 < ∑ q, Fintype.card (Y q)) :
    ∃ i j, i ≠ j ∧ (∑ q, Fintype.card (Y q)) ≤ (agreement f i j)^2 := by
  classical
  let scores := (univ : Finset (I × I)).filter (fun t => t.1 ≠ t.2)
  have many : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne I
  have nonempty : scores.Nonempty := ⟨(a,b), by simpa [scores] using hab⟩
  let score (t : I × I) := agreement f t.1 t.2
  obtain ⟨⟨i,j⟩, hmem, best⟩ := scores.exists_max_image score nonempty
  refine ⟨i, j, (mem_filter.mp hmem).2, agreement_bound f large ?_⟩
  intro u v huv
  exact best (u,v) (by simpa [scores] using huv)

end Labels

theorem commuting_agreement {G X I : Type*} [CommGroup G] [MulAction G X]
    [Fintype X] [Nonempty X] [Fintype I] (a : I → G) (large : Fintype.card X < Fintype.card I) :
    ∃ i j, i ≠ j ∧ Fintype.card X ≤ (Nat.card {x : X // a i • x = a j • x})^2 := by
  classical
  let Q := orbitRel.Quotient G X
  let Y (q : Q) := orbit G q.out
  let : Fintype Q := Fintype.ofFinite Q
  let (q : Q) : Fintype (Y q) := Fintype.ofFinite _
  let label (q : Q) (i : I) : Y q := ⟨a i • q.out, a i, rfl⟩
  have total : Fintype.card X = ∑ q, Fintype.card (Y q) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (selfEquivSigmaOrbits G X)
  obtain ⟨i,j,ne,spread⟩ := exists_agreement label (total ▸ large) (total ▸ Fintype.card_pos)
  refine ⟨i,j,ne, (total ▸ spread : Fintype.card X ≤ (agreement label i j)^2).trans ?_⟩
  apply Nat.pow_le_pow_left
  let T := {q : Q // label q i = label q j}
  have count : agreement label i j = Fintype.card ((q : T) × Y q.1) := by
    rw [Fintype.card_sigma]
    unfold agreement
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [count, Nat.card_eq_fintype_card]
  let e := selfEquivSigmaOrbits G X
  let incl (v : (q : T) × Y q.1) : (q : Q) × Y q := ⟨v.1.1, v.2⟩
  have inject : Function.Injective incl := by
    rintro ⟨⟨q,hq⟩,x⟩ ⟨⟨r,hr⟩,y⟩ eq
    cases eq; rfl
  let forget (v : (q : T) × Y q.1) : X := e.symm (incl v)
  have same (v : (q : T) × Y q.1) : a i • forget v = a j • forget v := by
    obtain ⟨⟨q,hq⟩,x⟩ := v
    have eq : a i • q.out = a j • q.out := congrArg Subtype.val hq
    change a i • (x : X) = a j • (x : X)
    obtain ⟨g, hx⟩ := x.2
    rw [← hx, smul_comm (a i) g, smul_comm (a j) g, eq]
  exact Fintype.card_le_of_injective (fun v => (⟨forget v, same v⟩ : {x : X // a i • x = a j • x}))
    (fun _ _ eq => inject (e.symm.injective (congrArg Subtype.val eq)))

end BabaiSeressCommutingWords

#print axioms BabaiSeressCommutingWords.commuting_agreement
