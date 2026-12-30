import NoLoss

/-!
Two integer prices for n=4 and c=9.
Liuning Peng with OpenAI Codex. A paper proof of the whole family
c=2n+1 was reported by @Alex-Bouchet in board note 3264765.
-/
namespace Savings.Nine
open Finset PositiveBlocks
variable {B : Bag} {P : Pool}

def second (i : ℕ) := if i=1 then 12 else if i=2 then 8 else if i<5 then 14 else 28

lemma prefix_bound (j : ℕ) (small : j<9) :
    (∑ i ∈ range j, raw (i+1)) ≤ ∑ i ∈ range j, second (i+1) := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [sum_range_succ,sum_range_zero,zero_add] <;> decide

lemma all {k : ℕ} {y : ℕ → ℕ} (small : k<9) (down : Down k y) :
    charge raw (band k y) ≤ charge second (band k y) := by
  have one (f : ℕ → ℕ) (j : ℕ) : charge f (row j) = ∑ i ∈ range j, f (i+1) := by
    rw [row,map_sum]
    apply sum_congr rfl
    intro i _
    change (({i+1} : Bag).map f).sum = _
    simp
  obtain ⟨ls,e,sort,h⟩ := layers k y down
  rw [← e];clear e sort
  induction ls with
  | nil => simp [rows]
  | cons l ls ih =>
    have lc := (h l (by simp)).2.trans_lt small
    rw [rows,map_add,map_add,one,one]
    exact Nat.add_le_add (prefix_bound l lc) (ih fun i hi => h i (by simp [hi]))

lemma overcharged {f : ℕ → ℕ} (avg : 28*P.card ≤ charge f P.sum)
    (hb : B ∈ P) (strict : charge f B < 28) :
    ∃ A ∈ P, 28 < charge f A := by
  by_contra! no
  have bound (S : Pool) (inc : ∀ X ∈ S, X ∈ P) : charge f S.sum ≤ 28*S.card := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons X S ih =>
      have := no X (inc _ (by simp))
      have := ih (fun Y hy => inc _ (by simp [hy]))
      rw [Multiset.sum_cons,map_add,Multiset.card_cons]
      omega
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hb
  have := bound R (fun Y hy => by rw [e]; simp [hy])
  rw [e,Multiset.sum_cons,map_add,Multiset.card_cons] at avg
  omega

lemma first_small (leg : Legal 9 B) (bad : B.sum<5) : charge (price 9 5 false) B < 28 := by
  have eq : charge (price 9 5 false) B = charge raw B := by
    apply price_eq
    intro i hi
    obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hi
    rw [e,Multiset.sum_cons] at bad
    rw [price,if_neg (by omega),if_neg (by simp)]
  have := leg.cap
  rw [eq,raw_total];unfold weight at *;omega

lemma real_donor (leg : Legal 9 B) (tight : Tight 5 B)
    (big : 28 < charge (price 9 5 false) B) :
    ∃ a R, B=a ::ₘ R ∧ 2≤a ∧ a≤3 ∧ 4≤R.sum := by
  have pos := leg.pos
  have cap := leg.cap
  have two : 2 ≤ B.card := by
    by_contra! tiny
    induction B using Multiset.induction_on with
    | empty => simp at big
    | cons a B _ =>
      rw [Multiset.card_cons] at tiny
      have z := Multiset.card_eq_zero.mp (show B.card=0 by omega)
      rw [charge_cons,z,map_zero] at big
      simp only [price,Bool.false_eq_true, false_and,↓reduceIte,raw] at big
      split at big <;> omega
  have eq : charge (price 9 5 false) B = charge raw B := by
    apply price_eq;intro i hi
    have := other_small tight two pos i hi
    rw [price,if_neg (by omega),if_neg (by simp)]
  rw [eq,raw_total] at big
  obtain ⟨a,R,e,lo⟩ := min_item (B:=B) (by omega)
  have pa := pos a (by rw [e];simp)
  have t := tight a R e
  have ls := card_cost (B:=R) (a:=a) (fun i hi => lo i (by rw [e];simp [hi]))
  have rel : B.card=R.card+1 ∧ B.sum=a+R.sum := by simp [e]
  unfold weight at cap
  have aa : 2≤a := by omega
  have r2 := Nat.mul_le_mul_right R.card aa
  have a1 := Nat.mul_le_mul_left a (show 1≤R.card by omega)
  have cs : R.card=1 ∨ R.card=2 := by omega
  rcases cs with cs|cs
  · rw [cs,mul_one] at ls
    exact ⟨a,R,e,aa,by omega,by omega⟩
  · rw [cs,mul_two] at ls
    exact ⟨a,R,e,aa,by omega,by omega⟩

lemma second_small (pos : Pos B) (bad : B.sum<5) (few : B.count 1≤1) :
    charge second B < 28 := by
  by_cases empty : B.card=0
  · rw [Multiset.card_eq_zero.mp empty,map_zero];omega
  obtain ⟨a,R,e,lo⟩ := min_item (B:=B) (by omega)
  have pa := pos a (by rw [e];simp)
  have allR (i) (hi : i∈R) : 2≤i := by
    have := lo i (by rw [e];simp [hi])
    by_contra! h
    have one : 0 < R.count 1 := Multiset.count_pos.mpr (by rwa [← show i=1 by omega])
    rw [e,show a=1 by omega,Multiset.count_cons,if_pos rfl] at few;omega
  have lc := card_cost allR
  rw [e,Multiset.sum_cons] at bad
  rw [e,charge_cons]
  by_cases z : R.card=0
  · rw [Multiset.card_eq_zero.mp z,map_zero];unfold second;split_ifs <;> omega
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
  have ax := lo x (by rw [e];simp)
  rw [Multiset.sum_singleton] at bad
  change second a + charge second (x ::ₘ 0) < _
  rw [charge_cons,map_zero]
  unfold second;split_ifs <;> omega

lemma twos_forced (pos : Pos B) (tight : Tight 5 B)
    (big : 28 < charge second B) : 2≤B.count 1 := by
  by_contra! few
  have nonempty : 1≤B.card := by
    by_contra! e;rw [Multiset.card_eq_zero.mp (show B.card=0 by omega),map_zero] at big;omega
  obtain ⟨a,R,e,lo⟩ := min_item nonempty
  have pa := pos a (by rw [e];simp)
  have tr := tight a R e
  have allR (i) (hi : i∈R) : 2≤i := by
    have := lo i (by rw [e];simp [hi])
    by_contra! h
    have one : 0<R.count 1 := Multiset.count_pos.mpr (by rwa [← show i=1 by omega])
    rw [e,show a=1 by omega,Multiset.count_cons,if_pos rfl] at few;omega
  have lc := card_cost allR
  rw [e,charge_cons] at big
  by_cases z : R.card=0
  · rw [Multiset.card_eq_zero.mp z,map_zero] at big
    unfold second at big;split_ifs at big <;> omega
  obtain ⟨x,T,ex,_⟩ := min_item (B:=R) (by omega)
  have px := allR x (by rw [ex];simp)
  have ax := lo x (by rw [e,ex];simp)
  rw [ex,Multiset.sum_cons] at tr
  rw [ex,Multiset.card_cons,Multiset.sum_cons] at lc
  rw [ex,charge_cons] at big
  by_cases t : T.card=0
  · rw [Multiset.card_eq_zero.mp t,map_zero] at big
    unfold second at big;split_ifs at big <;> omega
  obtain ⟨y,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
  have py := allR y (by rw [ex];simp)
  rw [Multiset.sum_singleton] at tr
  change 28 < second a + (second x + charge second (y ::ₘ 0)) at big
  rw [charge_cons,map_zero] at big
  have sx : second x=8 := by rw [show x=2 by omega];rfl
  have sy : second y=8 := by rw [show y=2 by omega];rfl
  rw [sx,sy] at big
  unfold second at big;split_ifs at big <;> omega

end Savings.Nine
