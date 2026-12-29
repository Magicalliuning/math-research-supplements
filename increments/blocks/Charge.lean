import Savings
/-!
Two integer prices for the length-repair argument. All prices are doubled.
Liuning Peng with OpenAI Codex, following @Alex-Bouchet's notes 3261370
and 3262445 on the Denewade 2.27 board. At the midpoint of an odd threshold
the second price is 6 times the midpoint index except for s=3.
-/
open Finset
namespace Savings

def raw (i : ℕ) := 4*i+2

def price (c s : ℕ) (second : Bool) (i : ℕ) :=
  if s ≤ i then 2*(c+s)
  else if second = true ∧ s ≤ 2*i+1 then min (3*s) (6*i+(if s=3 then 2 else 0))
  else raw i

def charge (f : ℕ → ℕ) : Bag →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)

lemma charge_cons (f : ℕ → ℕ) (p : ℕ) (D : Bag) :
    charge f (p ::ₘ D) = f p + charge f D := by
  change ((p ::ₘ D).map f).sum = f p + (D.map f).sum
  simp

lemma bound {f g : ℕ → ℕ} {A : Bag} (h : ∀ i ∈ A, f i ≤ g i) :
    charge f A ≤ charge g A := Multiset.sum_map_le_sum_map f g h

lemma raw_total (A : Bag) : charge raw A = 4*A.sum + 2*A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons i A ih =>
    rw [charge_cons,ih,Multiset.sum_cons,Multiset.card_cons,raw];omega

lemma range_raw (j : ℕ) :
    ∑ i ∈ range j, raw (i+1) = 2*j*(j+2) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ,ih,raw]; ring

lemma lower_range (c s : ℕ) (second : Bool) (j : ℕ) (hj : j < s) :
    2*j*(j+2) ≤ ∑ i ∈ range j, price c s second (i+1) := by
  by_cases first : second = false ∨ 2*j+1 < s
  · rw [← range_raw]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have ne : ¬(second = true ∧ s ≤ 2*(i+1)+1) := by
      rcases first with e|e
      · simp [e]
      · omega
    rw [price,if_neg (by omega),if_neg ne]
  have sec : second = true := by cases second <;> simp_all
  subst second
  let r := s/2
  have er : s=2*r ∨ s=2*r+1 := by dsimp [r];omega
  by_cases z : s ≤ 1
  · have : j=0 := by omega
    simp [this]
  have small : ∑ i ∈ range (r-1), price c s true (i+1) = 2*(r-1)*(r-1+2) := by
    rw [← range_raw]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold price; split_ifs <;> first | rfl | omega
  have mid : price c s true r = min (3*s) (6*r+(if s=3 then 2 else 0)) := by
    rw [price,if_neg (by omega),if_pos ⟨rfl,by omega⟩]
  have th : ∑ i ∈ range r, price c s true (i+1) =
      2*(r-1)*(r-1+2) + min (3*s) (6*r+(if s=3 then 2 else 0)) := by
    have eq := sum_range_succ (fun i => price c s true (i+1)) (r-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r),small,mid] at eq
    exact eq
  let t := j-r
  have jt : j=r+t := by dsimp [t]; omega
  have tail : (∑ i ∈ range t, price c s true (r+i+1)) = t*(3*s) := by
    calc
      _ = ∑ _i ∈ range t, 3*s := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [price,if_neg (by omega),if_pos ⟨rfl,by omega⟩,min_eq_left (by omega)]
      _ = _ := by simp
  rw [jt,sum_range_add,th,tail]
  have eq : r-1+1 = r := by omega
  rcases er with er|er
  · rw [min_eq_left (by omega)]
    have le : t+1 ≤ r := by omega
    nlinarith [Nat.mul_le_mul_left (t+1) le]
  · rw [min_eq_right (by split_ifs <;> omega)]
    have le : t ≤ r := by omega
    split_ifs with h3
    · nlinarith [Nat.mul_le_mul_left t le]
    · have rr : 2 ≤ r := by omega
      nlinarith [Nat.mul_le_mul_left t le]

lemma price_range {c s : ℕ} (ps : 1 ≤ s) (second : Bool) (j : ℕ) (jc : j < c) :
    (∑ i ∈ range j, raw (i+1)) ≤ ∑ i ∈ range j, price c s second (i+1) := by
  rw [range_raw]
  rcases lt_or_ge j s with h|h
  · exact lower_range _ _ _ _ h
  let t := j-(s-1)
  have jt : j=s-1+t := by dsimp [t]; omega
  have tail : (∑ i ∈ range t, price c s second (s-1+i+1)) = t*(2*(c+s)) := by
    calc
      _ = ∑ _i ∈ range t, 2*(c+s) := sum_congr rfl fun _ _ => if_pos (by omega)
      _ = _ := by simp
  rw [jt,sum_range_add,tail]
  have lr := lower_range c s second (s-1) (by omega)
  have e : s-1+1 = s := by omega
  have le : s-1+t+1 ≤ c := by omega
  nlinarith [Nat.mul_le_mul_left t le]

lemma sum_bound {A : Bag} {f : ℕ → ℕ} {r : ℕ} (h : ∀ i ∈ A, f i ≤ r*i) :
    charge f A ≤ r*A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    have le := ih (fun i hi => h i (by simp [hi]))
    rw [charge_cons,Multiset.sum_cons,mul_add]
    exact Nat.add_le_add (h x (by simp)) le

lemma strict_bad {c s : ℕ} {B : Bag} (pos : Pos B) (bad : B.sum < s)
    (sc : 2*s ≤ c) (u : Bool) : charge (price c s u) B < 2*(c+s) := by
  have test (i) (hi : i ∈ B) : i < s := by
    obtain ⟨T,h⟩ := Multiset.exists_cons_of_mem hi
    rw [h,Multiset.sum_cons] at bad; omega
  by_cases three : s = 3
  · have le : charge (price c s u) B ≤ 8*B.sum := by
      apply sum_bound
      intro i hi
      have := pos i hi
      rw [price,if_neg (not_le_of_gt (test i hi))]
      unfold raw; split_ifs <;> omega
    omega
  · have le : charge (price c s u) B ≤ 6*B.sum := by
      apply sum_bound
      intro i hi
      have := pos i hi
      rw [price,if_neg (not_le_of_gt (test i hi)),if_neg three]
      unfold raw; split_ifs <;> omega
    omega

def Tight (s : ℕ) (B : Bag) := ∀ i R, B = i ::ₘ R → R.sum < s

lemma min_item {B : Bag} (pos : 1 ≤ B.card) :
    ∃ i R, B = i ::ₘ R ∧ ∀ j ∈ B, i ≤ j := by
  have ne : B.toFinset.Nonempty := by
    by_contra! emp
    have eq : B=0 := by simpa using emp
    simp [eq] at pos
  let i := B.toFinset.min' ne
  have mem : i ∈ B := Multiset.mem_toFinset.mp (Finset.min'_mem _ ne)
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem mem
  exact ⟨i,R,e,fun j hj => Finset.min'_le _ j (Multiset.mem_toFinset.mpr hj)⟩

lemma card_cost {B : Bag} {a : ℕ} (h : ∀ j ∈ B, a ≤ j) :
    a*B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons i B ih =>
    have := ih (fun j hj => h j (by simp [hj]))
    have := h i (by simp)
    rw [Multiset.card_cons,Multiset.sum_cons,Nat.mul_succ]; omega

lemma three_bound {s : ℕ} {B : Bag} (pos : Pos B) (tight : Tight s B)
    (size : 3 ≤ B.card) : charge raw B ≤ 6*s := by
  obtain ⟨i,R,e,lo⟩ := min_item (B:=B) (by omega)
  have pi := pos i (by rw [e];simp)
  have cap := tight i R e
  have lin := card_cost (B:=R) (a:=i) (fun j hj => lo j (by rw [e]; simp [hj]))
  rw [e,Multiset.card_cons] at size
  rw [raw_total,e,Multiset.sum_cons,Multiset.card_cons]
  nlinarith [Nat.mul_le_mul (show 1 ≤ i by omega) (show 2 ≤ R.card by omega),
    Nat.mul_le_mul_left (i-1) (show 2 ≤ R.card by omega),
    show i-1+1=i by omega]

end Savings
