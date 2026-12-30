import RunCuts
import Prescribed

/-!
An inventory calculation for cutting positive groups. Liuning Peng with
OpenAI Codex. The supplies of different runs are disjoint.
-/
namespace RunCuts
open PositiveBlocks Finset
variable {n c m p q : ℕ} {A B : Bag}

lemma at_least_two (pc : 0<c) (low : ∀ v ∈ A, v<c) (eq : A.sum=c) : 2≤A.card := by
  by_contra! few
  by_cases z : A.card=0
  · rw [Multiset.card_eq_zero.mp z,Multiset.sum_zero] at eq;omega
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (show A.card=1 by omega)
  have := low x (by simp)
  rw [Multiset.sum_singleton] at eq;omega

lemma two_each (pack : Pack c A) (pc : 0<c) (low : ∀ v ∈ A, v<c)
    (total : A.sum=c*p) : 2*p ≤ A.card := by
  induction pack generalizing p with
  | empty =>
    simp [pc.ne'] at total
    simp [total]
  | @cons B R w _ ih =>
    rw [Multiset.sum_add,w] at total
    cases p with
    | zero => simp
    | succ p =>
      rw [Nat.mul_succ] at total
      have br := at_least_two pc (fun v hv => low v (by simp [hv])) w
      have rr := ih (p:=p) (fun v hv => low v (by simp [hv])) (by omega)
      rw [Multiset.card_add];omega

/-- A long positive group contains at least n−1 entries beyond its
mandatory first two. Charge one pair of complete layers per such group. -/
theorem cut_by_budget (hn : 3≤n) (pc : 0<c) (pack : Pack c A)
    (bounds : ∀ v ∈ A, 0<v ∧ v<c) (total : A.sum=c*p)
    (budget : A.card < 2*p+(n-1)*(q+1)) : Short n c (A+q • double c) := by
  have unused_all : Short n c (double c) := unused (by omega) (fun _ h => h)
  induction pack generalizing p q with
  | empty => rw [zero_add];exact unused_all.copies q
  | @cons B R w rest ih =>
    have lb (v) (hv : v ∈ B) := bounds v (by simp [hv])
    have lr (v) (hv : v ∈ R) := bounds v (by simp [hv])
    rw [Multiset.sum_add,w] at total
    rw [Multiset.card_add] at budget
    cases p with
    | zero => simp at total;omega
    | succ p =>
      rw [Nat.mul_succ] at total
      have tr : R.sum=c*p := by omega
      by_cases small : B.card ≤ n
      · have := at_least_two pc (fun v hv => (lb v hv).2) w
        rw [add_assoc]
        exact (Short.one w small).add (ih lr tr (by omega))
      · have bound := two_each rest pc (fun v hv => (lr v hv).2) tr
        cases q with
        | zero => rw [Nat.zero_add,mul_one] at budget;omega
        | succ q =>
          rw [Nat.mul_succ (n-1) (q+1)] at budget
          have top := cut_run hn pc (fun v hv => (lb v hv).1) w
          have tail := ih lr tr (q:=q) (by omega)
          rw [succ_nsmul]
          convert top.add tail using 1
          ac_rfl

lemma card_copies (B : Bag) (r : ℕ) : (r • B).card=r*B.card := by
  induction r with
  | zero => simp
  | succ r ih => rw [succ_nsmul,Multiset.card_add,ih,Nat.succ_mul]

lemma sum_copies (B : Bag) (r : ℕ) : (r • B).sum=r*B.sum := by
  induction r with
  | zero => simp
  | succ r ih => rw [succ_nsmul,Multiset.sum_add,ih,Nat.succ_mul]

lemma split_band (pc : 1≤c) (y : ℕ → ℕ) (down : Down c y)
    (avail : 2*q≤y (c-1)) :
    band c y = band (c-1) (fun i => y i-2*q) +
      q • double c + Multiset.replicate (y c) c := by
  have cap (i) (hi : i ∈ range (c-1)) : 2*q≤y (i+1) := by
    have := mem_range.mp hi
    exact avail.trans (down (i+1) (c-1) (by omega) (by omega) (by omega))
  have base : band c y = band (c-1) y + Multiset.replicate (y c) c := by
    cases c with
    | zero => omega
    | succ j => simp [band,sum_range_succ]
  rw [base,double_formula pc,nsmul_add,← add_nsmul,← two_mul q]
  congr 1
  have dist (l) : (2*q) • row l = ∑ i ∈ range l, Multiset.replicate (2*q) (i+1) := by
    unfold row
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ,sum_range_succ (fun i => Multiset.replicate _ _),
        nsmul_add,Multiset.nsmul_singleton,ih]
  rw [dist,band,band,← sum_add_distrib]
  apply sum_congr rfl;intro i hi
  rw [← Multiset.replicate_add,Nat.sub_add_cancel (cap i hi)]

/-- A complete sufficient condition for bounded positive rows. Only
positive counts are required to be nonincreasing. -/
theorem positive_short (hn : 3≤n) (pc : 1≤c)
    (y : ℕ → ℕ) (down : Down c y) (wt : (band c y).sum=c*m)
    (avail : 2*q≤y (c-1))
    (room : (band c y).card + y c < 2*m + (n-1)*(q+1)) :
    Short n c (band c y) := by
  let X := band (c-1) (fun i => y i-2*q)
  have e : band c y=X + q • double c + Multiset.replicate (y c) c := split_band pc y down avail
  have w := wt
  rw [e,Multiset.sum_add,Multiset.sum_add,sum_copies,double_sum,Multiset.sum_replicate,smul_eq_mul] at w
  have equ : X.sum + c*(q*(c-1)+y c) = c*m := by
    rw [← w];ring
  have dv : c ∣ X.sum := by
    exact (Nat.dvd_add_iff_left (dvd_mul_right c (q*(c-1)+y c))).mpr
      (by rw [equ];exact dvd_mul_right c m)
  have copy := dv
  obtain ⟨p,tp⟩ := dv
  have number : p+(q*(c-1)+y c)=m := by
    rw [tp,← Nat.mul_add] at equ
    exact Nat.eq_of_mul_eq_mul_left pc equ
  have domain : Down (c-1) (fun i => y i-2*q) :=
    fun i j hi ij jc => Nat.sub_le_sub_right (down i j hi ij (by omega)) _
  have packed : Pack c X := (positive_all c pc).small (by omega) _ domain copy
  have limits (i) (hi : i ∈ X) : 0<i ∧ i<c := by have := band_mem hi;omega
  rw [e,Multiset.card_add,Multiset.card_add,card_copies,double_card,Multiset.card_replicate] at room
  have budget : X.card < 2*p + (n-1)*(q+1) := by nlinarith only [number,room]
  have tops : Short n c (Multiset.replicate (y c) c) := by
    simpa only [Multiset.nsmul_singleton] using
      (Short.one (A:=({c} : Bag)) (c:=c) (n:=n) (by simp) (by simp;omega)).copies (y c)
  rw [e]
  exact (cut_by_budget hn pc packed limits tp budget).add tops
end RunCuts
