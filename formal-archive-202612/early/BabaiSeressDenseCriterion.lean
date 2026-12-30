import BabaiSeressMatchingPinned
import BabaiSeressOrderWindow

/-!
# 原猜想与具有正比例不动点的短对合

密度下界、词长指数和次数门槛均先于 `n` 与生成集选定。
正向取一个双换位；反向用标记循环的平均定理，最后处理门槛以下的全部次数。
-/

namespace BabaiSeressDenseCriterion

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressMatchingPinned
  BabaiSeressQuarterSupport BabaiSeressOrderWindow

theorem word_budget {n q s E D : ℕ} (hn : 8*E ≤ n) (np : 0<n) :
    (2*n^D+2*conjugatorCost n q s)*E ≤ n^(max D (2*q+8*s)+1) := by
  let J := max D (2*q+8*s)
  have d : n^D ≤ n^J := Nat.pow_le_pow_right np (le_max_left ..)
  have u : n^(2*q+8*s) ≤ n^J := Nat.pow_le_pow_right np (le_max_right ..)
  have v : n^(2*q) ≤ n^J := Nat.pow_le_pow_right np (by dsimp [J]; omega)
  have h : conjugatorCost n q s ≤ 3*n^J := by
    have e : n^(2*q+2*s)*(2*(n^(2*s))^3)=2*n^(2*q+8*s) := by
      rw [show 2*q+8*s=(2*q+2*s)+(2*s)*3 by ring, pow_add, pow_mul]
      ring
    dsimp only [conjugatorCost]
    rw [e]
    omega
  calc
    _ ≤ (8*n^J)*E := Nat.mul_le_mul_right _ (by omega)
    _ = (8*E)*n^J := by ring
    _ ≤ n*n^J := Nat.mul_le_mul_right _ hn
    _ = _ := (pow_succ' ..).symm

private theorem double_transposition {n : ℕ} (hn : 8 ≤ n) :
    ∃ t : alternatingGroup (Fin n), t≠1 ∧ t*t=1 ∧ (t : Perm (Fin n)).support.card ≤ 4 := by
  classical
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  have ab : a≠b := by simp [a,b]
  have ac : a≠c := by simp [a,c]
  have ad : a≠d := by simp [a,d]
  have bc : b≠c := by simp [b,c]
  have bd : b≠d := by simp [b,d]
  have cd : c≠d := by simp [c,d]
  let p := swap a b * swap c d
  let t : alternatingGroup (Fin n) := ⟨p,by simp [p,mem_alternatingGroup,ab,cd]⟩
  have dis : Disjoint (swap a b) (swap c d) := by
    apply disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases ha : x=a
    · exact Or.inr (ha ▸ swap_apply_of_ne_of_ne ac ad)
    by_cases hb : x=b
    · exact Or.inr (hb ▸ swap_apply_of_ne_of_ne bc bd)
    exact Or.inl (swap_apply_of_ne_of_ne ha hb)
  have cost : p.support ⊆ {a,b,c,d} := by
    intro x hx
    by_contra miss
    simp only [mem_insert,mem_singleton,not_or] at miss
    exact mem_support.mp hx (by simp [p,mul_apply,swap_apply_of_ne_of_ne miss.1 miss.2.1,
      swap_apply_of_ne_of_ne miss.2.2.1 miss.2.2.2])
  refine ⟨t,?_,?_,?_⟩
  · intro e
    have fix : p a=a := congrArg (fun z : alternatingGroup (Fin n) => (z : Perm (Fin n)) a) e
    simp [p,mul_apply,swap_apply_of_ne_of_ne ac ad,ab.symm] at fix
  · apply Subtype.ext
    change p*p=1
    calc
      _ = swap a b * (swap c d * swap a b) * swap c d := by dsimp [p]; group
      _ = (swap a b * swap a b) * (swap c d * swap c d) := by rw [dis.commute.eq.symm]; group
      _ = 1 := by simp
  · have cap : ({a,b,c,d} : Finset (Fin n)).card ≤ 4 := by
      grw [card_insert_le,card_insert_le,card_insert_le,card_singleton]
    exact (card_le_card cost).trans cap

theorem conjecture_iff_short_dense_involution :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
      ∃ C D N : ℕ, 0<C ∧ ∀ n : ℕ, N ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
        Subgroup.closure S=⊤ → ∃ t : alternatingGroup (Fin n),
          t≠1 ∧ t*t=1 ∧ Short S (n^D) t ∧ C*(t : Perm (Fin n)).support.card+n ≤ C*n := by
  constructor
  · rintro ⟨D,bound⟩
    refine ⟨2,D,8,by decide,fun n hn S gen => ?_⟩
    obtain ⟨t,ne,tt,density⟩ := double_transposition hn
    exact ⟨t,ne,tt,short_of_global_diameter gen (by exact_mod_cast bound n) t,by omega⟩
  · rintro ⟨C,D,N,cp,get⟩
    let s := 64*C
    let E := (128*s).factorial
    let q := E+1
    let M := max N (8*C*s+2*q+16*q)
    let J := max M (max D (2*q+8*s)+1)
    apply conjecture_iff_quarter_support.mpr
    refine ⟨J,fun n hn S gen => ?_⟩
    by_cases big : M ≤ n
    · have room : 8*C*s+2*q ≤ n := by dsimp [M] at big; omega
      have large : 16*q ≤ n := by dsimp [M] at big; omega
      obtain ⟨t,ne,tt,tc,density⟩ := get n ((le_max_left ..).trans big) S gen
      obtain ⟨w,nw,wc,small⟩ := quarter_of_dense_involution gen tc ne tt cp
        (s := s) le_rfl (E := E) rfl (by simpa only [Fintype.card_fin] using room)
        (by simpa only [Fintype.card_fin] using large)
        (by simpa only [Fintype.card_fin] using density)
      rw [Fintype.card_fin] at wc small
      refine ⟨w,nw,short_mono ?_ wc,small⟩
      exact (word_budget (by dsimp only [q] at large; omega) (by omega)).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    · obtain ⟨t,ne,_,small⟩ := double_transposition (show 8 ≤ n by omega)
      obtain ⟨y,yc,hit⟩ := short_transporter gen (1 : alternatingGroup (Fin n)) t
      have eq : y=t := by simpa using hit
      refine ⟨t,ne,short_mono ?_ (eq ▸ yc),by omega⟩
      calc
          Fintype.card (alternatingGroup (Fin n)) ≤ Fintype.card (Perm (Fin n)) :=
            Fintype.card_le_of_injective _ Subtype.val_injective
          _ = n.factorial := by simp [Fintype.card_perm]
          _ ≤ n^n := n.factorial_le_pow
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [J]; omega)

end BabaiSeressDenseCriterion

#print axioms BabaiSeressDenseCriterion.conjecture_iff_short_dense_involution
