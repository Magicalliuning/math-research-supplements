import LinearTrade

/-!
Finding a donor with enough weight left above two.
Liuning Peng with OpenAI Codex following @Alex-Bouchet #3265117.
-/
namespace Savings.Linear
open Finset PositiveBlocks

def index (i : ℕ) := if i = 1 then 0 else i

def pay (s b i : ℕ) := if i ≤ b then index i else s

def surplus (B : Bag) := B.sum - B.card

def Rich (b : ℕ) (B : Bag) :=
  ∃ p R, B=p ::ₘ R ∧ 2 ≤ p ∧ b ≤ surplus R ∧ ∃ q ∈ R, p ≤ q

variable {b s c K : ℕ} {A B : Bag} {P : Pool}

lemma idx (A : Bag) : charge index A + A.count 1 = A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    rw [charge_cons,Multiset.count_cons,Multiset.sum_cons]
    unfold index at *
    split_ifs <;> omega

lemma pay_range (_pb : 1 ≤ b) (cs : c+b=2*s) (j : ℕ) (jc : j<c) :
    (∑ i ∈ range j, index (i+1)) ≤ ∑ i ∈ range j, pay s b (i+1) := by
  by_cases small : j ≤ b
  · apply sum_le_sum;intro i hi
    rw [pay,if_pos (by have := mem_range.mp hi;omega : i+1 ≤ b)]
  let l := j-b
  have eq : j=b+l := by unfold l;omega
  rw [eq,sum_range_add,sum_range_add]
  apply Nat.add_le_add
  · apply sum_le_sum; intro i hi
    rw [pay,if_pos (by have := mem_range.mp hi;omega : i+1 ≤ b)]
  · have bound : 2*(∑ i ∈ range l, index (b+i+1)) ≤ 2*(∑ i ∈ range l, pay s b (b+i+1)) := by
      rw [two_mul]
      conv_lhs => lhs; rw [← sum_range_reflect (fun i => index (b+i+1)) l]
      rw [← sum_add_distrib,mul_sum]
      apply sum_le_sum; intro i hi
      have := mem_range.mp hi
      rw [pay,if_neg (by omega)]
      have al : l-1-i+i+1=l := by omega
      have sz : b+b+l+1 ≤ 2*s := by omega
      have less (x : ℕ) : index x ≤ x := by unfold index; split <;> omega
      refine le_trans (Nat.add_le_add (less _) (less _)) ?_
      calc
        _ = b+b+(l-1-i+i+1)+1 := by ring
        _ ≤ _ := by rw [al];exact sz
    omega

lemma pay_all (pb : 1 ≤ b) (cs : c+b=2*s) (kc : K < c) {y : ℕ → ℕ} (hy : Down K y) :
    charge index (band K y) ≤ charge (pay s b) (band K y) := by
  have one (f : ℕ → ℕ) (j : ℕ) : charge f (row j) = ∑ i ∈ range j, f (i+1) := by
    rw [row,map_sum]
    apply sum_congr rfl
    intro i _
    change (({i+1} : Bag).map f).sum = _
    simp
  obtain ⟨ls,e,sort,h⟩ := layers K y hy
  rw [← e]
  clear e sort
  induction ls with
  | nil => simp [rows]
  | cons l ls ih =>
    have lc := (h l (by simp)).2.trans_lt kc
    rw [rows,map_add,map_add,one,one]
    exact Nat.add_le_add (pay_range pb cs l lc) (ih fun i hi => h i (by simp [hi]))

lemma surplus_cons {p : ℕ} (pr : Pos A) (pp : 1 ≤ p) :
    surplus (p ::ₘ A) + 1 = p + surplus A := by
  have := pr.le
  rw [surplus,surplus,Multiset.sum_cons,Multiset.card_cons]
  omega

lemma index_bound (pos : Pos A) : charge index A ≤ 2*surplus A := by
  induction A using Multiset.induction_on with
  | empty => simp [surplus]
  | cons x A ih =>
    obtain ⟨px,pa⟩ := pos_cons.mp pos
    have e := surplus_cons pa px
    have := ih pa
    rw [charge_cons]
    unfold index at *
    split_ifs <;> omega

lemma exists_high (_pos : Pos A) (large : 0 < surplus A) : ∃ v ∈ A, 2 ≤ v := by
  by_contra! small
  have h : A.sum ≤ A.card := by
    clear large _pos
    induction A using Multiset.induction_on with
    | empty => simp
    | cons i A ih =>
      have := small i (by simp)
      have := ih (fun j hj => small j (by simp [hj]))
      rw [Multiset.sum_cons,Multiset.card_cons];omega
  unfold surplus at large;omega

lemma minim (h : ∃ v ∈ B, 2 ≤ v) :
    ∃ p R, B=p ::ₘ R ∧ 2 ≤ p ∧ (∀ q ∈ R, 2 ≤ q → p ≤ q) := by
  let T := B.toFinset.filter (2 ≤ ·)
  have ht : T.Nonempty := by
    obtain ⟨v,hv,pv⟩ := h
    exact ⟨v,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hv,pv⟩⟩
  let p := T.min' ht
  obtain ⟨em,pp⟩ := mem_filter.mp (show p ∈ T from min'_mem T ht)
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp em)
  refine ⟨p,R,e,pp,?_⟩
  intro q hq pq
  exact min'_le T q (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (by rw [e];simp [hq]),pq⟩)

lemma cheap (pb : 1 ≤ b) (hs : 64*b ≤ s) (pos : Pos B) (low : surplus B < b) :
    charge (pay s b) B < s := by
  have small (i) (hi : i ∈ B) : i ≤ b := by
    obtain ⟨A,e⟩ := Multiset.exists_cons_of_mem hi
    rw [e] at low pos
    have := surplus_cons (pos_cons.mp pos).2 (pos_cons.mp pos).1
    omega
  have eq : charge (pay s b) B = charge index B := by
    apply price_eq; intro i hi; rw [pay,if_pos (small i hi)]
  have := index_bound pos
  omega

lemma ceiling (pb : 1 ≤ b) (hs : 64*b ≤ s) (pos : Pos B) (poor : ¬Rich b B) :
    charge (pay s b) B ≤ s := by
  by_cases high : ∃ v ∈ B, 2 ≤ v
  · obtain ⟨p,R,e,pp,lo⟩ := minim high
    have pr := (pos_cons.mp (e ▸ pos : Pos (p ::ₘ R))).2
    have small : surplus R < b := by
      by_contra! large
      obtain ⟨q,hq,h2⟩ := exists_high pr (by omega)
      exact poor ⟨p,R,e,pp,large,q,hq,lo q hq h2⟩
    have eq : charge (pay s b) R = charge index R := by
      apply price_eq
      intro i hi
      obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hi
      rw [eu] at small pr
      have := surplus_cons (pos_cons.mp pr).2 (pos_cons.mp pr).1
      rw [pay,if_pos (by omega)]
    rw [e,charge_cons,eq]
    have cap := index_bound pr
    by_cases very : b < p
    · have zero : surplus R=0 := by
        by_contra! ne
        obtain ⟨q,hq,pq⟩ := exists_high pr (by omega)
        have := lo q hq pq
        obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hq
        rw [eu] at small pr
        have := surplus_cons (pos_cons.mp pr).2 (pos_cons.mp pr).1
        omega
      rw [pay,if_neg (by omega)];omega
    · rw [pay,if_pos (by omega),index,if_neg (by omega)];omega
  · have zero : surplus B < b := by
      by_contra! large; exact high (exists_high pos (by omega))
    exact (cheap pb hs pos zero).le

lemma donor (pb : 1 ≤ b) (hs : 64*b ≤ s) (h : Best c s P)
    (v : B ∈ P) (low : surplus B < b)
    (price : s*P.card ≤ charge (pay s b) P.sum) :
    ∃ D ∈ P, Rich b D := by
  by_contra! no
  have strict := cheap pb hs (h.ok _ v).pos low
  have all (R : Pool) (sub : ∀ D ∈ R, D ∈ P) : charge (pay s b) R.sum ≤ s*R.card := by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons A R ih =>
      have av := sub A (by simp)
      have := ceiling pb hs (h.ok A av).pos (no A av)
      have := ih (fun D hd => sub D (by simp [hd]))
      rw [Multiset.sum_cons,map_add,Multiset.card_cons,Nat.mul_succ];omega
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem v
  have := all R (fun D hd => by rw [e]; simp [hd])
  rw [e,Multiset.sum_cons,map_add,Multiset.card_cons,Nat.mul_succ] at price
  omega

end Savings.Linear
