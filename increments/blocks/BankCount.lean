import BankPacket
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Counting the physical occurrences of each bank label. No
divisibility of m by q is required. Liuning Peng with OpenAI Codex. -/

namespace ExchangeBank
open Finset
variable {q s m l D : ℕ} {w : ℕ → ℕ}

def strip (m q l : ℕ) (f : ℕ → ℕ) : Bag :=
  ∑ i : Fin m, ∑ j ∈ range l, ({f j + i.val%q} : Bag)

def offset (q : ℕ) (w : ℕ → ℕ) (j : ℕ) := j*q+w j

lemma ordered (hw : Monotone w) (pq : 1 ≤ q) {i j x y : ℕ} (h : i<j) :
    offset q w i + x%q < offset q w j + y%q := by
  have a := Nat.mul_le_mul_right q (show i+1 ≤ j by omega)
  rw [Nat.succ_mul] at a
  have b := hw h.le
  have hx := Nat.mod_lt x pq
  unfold offset
  omega

lemma strip_count (hw : Monotone w) (pq : 1 ≤ q) (room : m ≤ s*q) (v : ℕ) :
    (strip m q l (offset q w)).count v ≤ s := by
  let U := (univ : Finset (Fin m)) ×ˢ range l
  let f := fun z : Fin m × ℕ => offset q w z.2 + z.1.val%q
  let T := U.filter fun z => v=f z
  let rank := fun z : Fin m × ℕ => z.1.val / q
  have inj : Set.InjOn rank (↑T) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    have eq := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
    change offset q w i + a.val%q = offset q w j + b.val%q at eq
    have ij : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim ((ordered (x:=a.val) (y:=b.val) hw pq h).ne eq)
      · exact h
      · exact False.elim ((ordered (x:=b.val) (y:=a.val) hw pq h).ne eq.symm)
    subst j
    change a.val/q=b.val/q at he
    have same : a.val%q = b.val%q := Nat.add_left_cancel eq
    have ab : a=b := by
      apply Fin.ext
      have x := Nat.mod_add_div a.val q
      rw [same,he,Nat.mod_add_div] at x
      exact x.symm
    rw [ab]
  have covered : T.image rank ⊆ range s := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pq).mpr (z.1.isLt.trans_le room))
  have c := card_le_card covered
  rw [card_image_of_injOn inj,card_range] at c
  have e : (strip m q l (offset q w)).count v=T.card := by
    unfold strip T U f
    rw [card_filter,sum_product]
    simp only [Multiset.count_sum',Multiset.count_singleton]
  rw [e]
  exact c

def loads (D m q l : ℕ) (w : ℕ → ℕ) : Bag :=
  ∑ i : Fin m, bank D q l (i.val%q) w

lemma loads_count (hw : Monotone w) (pq : 1 ≤ q) (room : m ≤ s*q)
    (bound : ∀ j < l, (j+1)*q+w j ≤ D+1) (v : ℕ) :
    (loads D m q l w).count v ≤ if v ≤ D then 4*s else 0 := by
  let z := fun _ : ℕ => 0
  let f := fun i : Fin m => fun j : ℕ => j*q+i.val%q
  have cap (i : Fin m) (j) (hj : j ∈ range l) : f i j + w j ≤ D := by
    have e := bound j (mem_range.mp hj)
    rw [Nat.succ_mul] at e
    have := Nat.mod_lt i.val pq
    unfold f;omega
  have low (u : ℕ) : (∑ i : Fin m, ∑ j ∈ range l,
      if u=f i j then 1 else 0) ≤ s := by
    have h := strip_count (w:=z) (l:=l) (by intro a b _;exact le_rfl) pq room u
    simpa only [strip,Multiset.count_sum',Multiset.count_singleton,offset,z,add_zero,f] using h
  have high (u : ℕ) : (∑ i : Fin m, ∑ j ∈ range l,
      if u=f i j+w j then 1 else 0) ≤ s := by
    have h := strip_count (l:=l) hw pq room u
    simp only [strip,Multiset.count_sum',Multiset.count_singleton,offset] at h
    convert h using 1
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [show f i j + w j = j*q+w j+i.val%q by unfold f;omega]
  by_cases vd : v ≤ D
  · rw [if_pos vd]
    have a (i : Fin m) (j) (hj : j ∈ range l) :
        (tile D (f i j) (w j)).count v =
        (if v=f i j then 1 else 0) + (if v=f i j+w j then 1 else 0) +
        (if D-v=f i j then 1 else 0) + (if D-v=f i j+w j then 1 else 0) := by
      have := cap i j hj
      simp only [tile,Multiset.count_add,Multiset.count_singleton,
        show v=D-f i j ↔ D-v=f i j by omega,
        show v=D-(f i j+w j) ↔ D-v=f i j+w j by omega]
    have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=range l) fun j hj => (a i j hj).le
    simp only [sum_add_distrib] at h
    have l1 := low v
    have h1 := high v
    have l2 := low (D-v)
    have h2 := high (D-v)
    simp only [loads,bank,Multiset.count_sum']
    apply h.trans
    omega
  · rw [if_neg vd]
    simp only [loads,bank,Multiset.count_sum']
    apply le_of_eq
    apply sum_eq_zero;intro i _
    apply sum_eq_zero;intro j hj
    have h := cap i j hj
    change (tile D (f i j) (w j)).count v=0
    simp only [tile,Multiset.count_add,Multiset.count_singleton,
      if_neg (show v ≠ f i j by omega),if_neg (show v ≠ f i j+w j by omega),
      if_neg (show v ≠ D-f i j by omega),if_neg (show v ≠ D-(f i j+w j) by omega),
      add_zero]
end ExchangeBank
