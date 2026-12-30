import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
An exchange with controlled change in length.

Liuning Peng with OpenAI Codex. The bound for irreducible pairs is the
one-sided inequality of Sahs, Sissokho and Torf, A zero-sum theorem over Z,
Theorem 1, arXiv:1212.2690. We give a direct proof by recording the
remaining sum differences before consuming a term from the left bag.
-/
namespace BlockTrade
open Finset
abbrev Bag := Multiset ℕ

/-- A cut through A into two nonempty parts, matched on the B side. -/
def Cut (A B : Bag) : Prop :=
  ∃ X U Y V : Bag, A = X+U ∧ B = Y+V ∧ 0 < X.card ∧ 0 < U.card ∧ X.sum = Y.sum

variable {A B X Y : Bag} {K : ℕ}

private lemma peel {s : Bag} (h : s ≠ 0) : ∃ y T, s = y ::ₘ T := by
  induction s using Multiset.induction_on with
  | empty => exact (h rfl).elim
  | cons y T _ => exact ⟨y,T,rfl⟩

/-- Before a step consuming from the left, the nonnegative difference of
remaining sums belongs to S. Revisiting it would make a cut. -/
private lemma walk (A B : Bag) (K : ℕ) (nocut : ¬ Cut A B)
    (small : ∀ y ∈ B, y ≤ K) (S : Finset ℕ) (gap : X.sum < Y.sum + K)
    (xa : X ≤ A) (yb : Y ≤ B)
    (allowed : ∀ U V : Bag, U ≤ X → V ≤ Y → 0 < U.card → V.sum ≤ U.sum →
       U.sum - V.sum < K → U.sum - V.sum ∈ S) :
    X.card ≤ S.card := by
  induction h : X.card + Y.card using Nat.strong_induction_on generalizing X Y S with
  | h n ih =>
    by_cases empty : X.card = 0
    · omega
    by_cases gt : X.sum < Y.sum
    · obtain ⟨y,T,ey⟩ := peel (s:=Y) (by
        intro e;rw [e,Multiset.sum_zero] at gt;omega)
      have ty : T ≤ Y := by rw [ey];exact (Multiset.lt_cons_self _ _).le
      have yk := small y (by
        obtain ⟨U,eu⟩ := exists_add_of_le yb
        rw [eu,ey];simp)
      rw [ey,Multiset.sum_cons] at gt
      rw [ey,Multiset.card_cons] at h
      exact ih _ (by omega : X.card + T.card < n) S (by omega) xa (ty.trans yb)
        (fun U V ux vt => allowed U V ux (vt.trans ty)) rfl
    · obtain ⟨x,T,ex⟩ := peel (s:=X) (by
        intro e;rw [e,Multiset.card_zero] at empty;contradiction)
      let d := X.sum-Y.sum
      have dm : d ∈ S := allowed X Y le_rfl le_rfl (by omega) (by omega) (by omega)
      have tx : T ≤ X := by rw [ex]; exact (Multiset.lt_cons_self _ _).le
      have ts : T.sum ≤ X.sum := by rw [ex,Multiset.sum_cons]; omega
      have xc : X.card=T.card+1 := by rw [ex,Multiset.card_cons]
      have act (U V : Bag) (ut : U ≤ T) (vy : V ≤ Y) (un : 0 < U.card)
          (ge : V.sum ≤ U.sum) (lt : U.sum-V.sum < K) : U.sum-V.sum ∈ S.erase d := by
        refine mem_erase.mpr ⟨?_, allowed U V (ut.trans tx) vy un ge lt⟩
        intro eq
        obtain ⟨R,er⟩ := exists_add_of_le (ut.trans tx)
        obtain ⟨W,ew⟩ := exists_add_of_le vy
        obtain ⟨M,em⟩ := exists_add_of_le xa
        obtain ⟨N,en⟩ := exists_add_of_le yb
        have xr : X.sum=U.sum+R.sum := by rw [er,Multiset.sum_add]
        have yw : Y.sum=V.sum+W.sum := by rw [ew,Multiset.sum_add]
        have uc := Multiset.card_le_card ut
        have cr : X.card = U.card + R.card := by rw [er,Multiset.card_add]
        apply nocut
        refine ⟨R,U+M,W,V+N,by rw [em,er];ac_rfl,by rw [en,ew];ac_rfl,
          by omega,by rw [Multiset.card_add];omega,?_⟩
        unfold d at eq;omega
      have c := ih _ (by omega : T.card + Y.card < n) (S.erase d)
        (by omega) (tx.trans xa) yb act rfl
      rw [card_erase_of_mem dm] at c
      have : 0 < S.card := card_pos.mpr ⟨_,dm⟩
      omega

/-- In an equal-sum pair that admits no balanced proper cut through A,
the number of entries in A is at most the largest permissible entry in B. -/
theorem irreducible_bound (pk : 0 < K) (eq : A.sum=B.sum)
    (small : ∀ y ∈ B, y ≤ K) (nocut : ¬ Cut A B) : A.card ≤ K := by
  have h := walk (X:=A) (Y:=B) A B K nocut small (range K) (by omega) le_rfl le_rfl
    (fun _ _ _ _ _ _ lt => mem_range.mpr lt)
  rwa [card_range] at h

/-- A length imbalance can be reduced by between one and K−1 places.
The two selected subbags have exactly the same sum. -/
theorem trade (pk : 0 < K) (eq : A.sum=B.sum) (diff : B.card < A.card)
    (pos : ∀ x ∈ A, 0 < x) (small : ∀ y ∈ B, y ≤ K) :
    ∃ X U Y V : Bag, A = X+U ∧ B = Y+V ∧ X.sum = Y.sum ∧
      Y.card < X.card ∧ X.card ≤ K ∧ 0 < Y.card := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases cut : Cut A B
    · obtain ⟨X,U,Y,V,ea,eb,hx,hu,e⟩ := cut
      have leX : X ≤ A := by rw [ea]; exact le_add_of_nonneg_right (Multiset.zero_le _)
      have leU : U ≤ A := by rw [ea]; exact le_add_of_nonneg_left (Multiset.zero_le _)
      have xc : A.card=X.card+U.card := by rw [ea,Multiset.card_add]
      have yc : B.card=Y.card+V.card := by rw [eb,Multiset.card_add]
      have ltX : X < A := lt_of_le_of_ne leX (by intro r; have := congrArg Multiset.card r; omega)
      have ltU : U < A := lt_of_le_of_ne leU (by intro r; have := congrArg Multiset.card r; omega)
      by_cases xy : Y.card < X.card
      · obtain ⟨L,M,R,N,ex,ey,h⟩ := ih X ltX e xy
          (fun x h => pos x (by rw [ea];simp [h])) (fun y h => small y (by rw [eb];simp [h]))
        exact ⟨L,M+U,R,N+V,by rw [ea,ex,add_assoc],by rw [eb,ey,add_assoc],h⟩
      · have uv : U.sum = V.sum := by
          rw [ea,eb,Multiset.sum_add,Multiset.sum_add] at eq;omega
        obtain ⟨L,M,R,N,eu,ev,h⟩ := ih U ltU uv (by omega)
          (fun x h => pos x (by rw [ea];simp [h])) (fun y h => small y (by rw [eb];simp [h]))
        exact ⟨L,M+X,R,N+Y,by rw [ea,eu];ac_rfl,by rw [eb,ev];ac_rfl,h⟩
    · have le := irreducible_bound pk eq small cut
      refine ⟨A,0,B,0,by simp,by simp,eq,diff,le,?_⟩
      by_contra! zero
      rw [Multiset.card_eq_zero.mp (show B.card=0 by omega),Multiset.sum_zero] at eq
      obtain ⟨x,T,e⟩ := peel (s:=A) (by
        intro e;rw [e,Multiset.card_zero] at diff;omega)
      have := pos x (by rw [e];simp)
      rw [e,Multiset.sum_cons] at eq
      omega
end BlockTrade
