import Charge
/-!
Donor shapes forced by the two prices. Liuning Peng with OpenAI Codex,
following @Alex-Bouchet's length repair (parent board 3262445).
-/
namespace Savings
open Finset
variable {c s : ℕ} {D : Bag}

lemma minimum_two {u : Bool} (sc : 2*s ≤ c) (pos : Pos D)
    (big : 2*(c+s) < charge (price c s u) D) : 2 ≤ D.card := by
  by_contra! tiny
  induction D using Multiset.induction_on with
  | empty => simp at big
  | cons a D _ =>
    rw [Multiset.card_cons] at tiny
    have z := Multiset.card_eq_zero.mp (show D.card = 0 by omega)
    rw [charge_cons,z,map_zero] at big
    unfold price raw at big
    split_ifs at big <;> omega

lemma other_small (tight : Tight s D) (two : 2 ≤ D.card) (_pos : Pos D) :
    ∀ p ∈ D, p < s := by
  intro p hp
  obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hp
  rw [e,Multiset.card_cons] at two
  obtain ⟨u,R,eq,_⟩ := min_item (B:=T) (by omega)
  rw [eq,Multiset.cons_swap] at e
  have := tight u _ e
  rw [Multiset.sum_cons] at this
  omega

lemma price_eq {f g : ℕ → ℕ} (same : ∀ i ∈ D, f i = g i) :
    charge f D = charge g D := by
  change (D.map f).sum = (D.map g).sum
  rw [Multiset.map_congr rfl same]

lemma first_pair (sc : 2*s ≤ c) (pos : Pos D) (tight : Tight s D)
    (big : 2*(c+s) < charge (price c s false) D) :
    ∃ p q : ℕ, D = {p,q} ∧ 1 ≤ p ∧ p ≤ q ∧ q < s ∧ s < 2*p ∧ 3*s < 4*q+2 := by
  have two := minimum_two sc pos big
  have small := other_small tight two pos
  have same : charge (price c s false) D = charge raw D := by
    apply price_eq
    intro i hi
    simp [price,not_le_of_gt (small i hi)]
  rw [same] at big
  have cnt : D.card = 2 := by
    by_contra ne
    have := three_bound pos tight (by omega)
    omega
  obtain ⟨p,R,e,lo⟩ := min_item (B:=D) (by omega)
  rw [e,Multiset.card_cons] at cnt
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
  have pp := pos p (by rw [e];simp)
  have pq := lo q (by rw [e];simp)
  have qs := small q (by rw [e];simp)
  rw [raw_total,e,Multiset.sum_cons,Multiset.sum_singleton,Multiset.card_cons,
    Multiset.card_singleton] at big
  exact ⟨p,q,e,pp,pq,qs,by omega,by omega⟩

lemma cost_small {v : ℕ} (sv : v < s) : price c s true v ≤ 3*s := by
  simp only [price,if_neg (not_le_of_gt sv),true_and,raw]
  split <;> omega

lemma second_many {g : ℕ} {R : Bag} (sc : 2*s ≤ c) (pg : 1 ≤ g)
    (pos : Pos R) (large : s ≤ 2*g+1) (gs : g < s)
    (tight : Tight s (g ::ₘ R)) (many : 3 ≤ R.card) :
    charge (price c s true) (g ::ₘ R) ≤ 2*(c+s) := by
  obtain ⟨y,T,e,lo⟩ := min_item (B:=R) (by omega)
  have py := pos y (by rw [e];simp)
  have tx := tight y (g ::ₘ T) (by rw [e,Multiset.cons_swap])
  rw [Multiset.sum_cons] at tx
  rw [e,Multiset.card_cons] at many
  have tc := card_cost (B:=T) (a:=y) (fun i hi => lo i (by rw [e]; simp [hi]))
  have extra : 2*y+T.card ≤ T.sum+2 := by
    nlinarith [Nat.mul_le_mul_left (y-1) (show 2 ≤ T.card by omega),show y-1+1=y by omega]
  have very (i) (hi : i ∈ R) : 2*i+1 < s := by
    obtain ⟨V,hv⟩ := Multiset.exists_cons_of_mem hi
    have c3 : 3 ≤ R.card := by rw [e,Multiset.card_cons];omega
    rw [hv,Multiset.card_cons] at c3
    obtain ⟨j,U,eu,_⟩ := min_item (B:=V) (by omega)
    have juu : g ::ₘ R = j ::ₘ g ::ₘ i ::ₘ U := by
      rw [hv,eu,Multiset.cons_swap i j,Multiset.cons_swap g j]
    have w := tight j _ juu
    simp only [Multiset.sum_cons] at w
    rw [eu,Multiset.card_cons] at c3
    have po : Pos U := by
      rw [hv,eu,pos_cons,pos_cons] at pos
      exact pos.2.2
    have := po.le
    omega
  have rawr : charge (price c s true) R = charge raw R := by
    apply price_eq
    intro i hi
    have := very i hi
    rw [price,if_neg (by omega),if_neg (by omega)]
  rw [charge_cons,rawr,raw_total,e,Multiset.sum_cons,Multiset.card_cons,
    price,if_neg (not_le_of_gt gs),if_pos ⟨rfl,large⟩,if_neg (by omega : s ≠ 3)]
  omega

lemma second_triple (sc : 2*s ≤ c) (pos : Pos D) (tight : Tight s D)
    (big : 2*(c+s) < charge (price c s true) D) :
    ∃ g x y : ℕ, D = {g,x,y} ∧ 1 ≤ y ∧ y ≤ x ∧ g < s ∧
      s ≤ 2*g+1 ∧ g+x < s ∧ x+y < s ∧ 3*s < 8*x+4 := by
  have two := minimum_two sc pos big
  have small := other_small tight two pos
  have three : 3 ≤ D.card := by
    by_contra! h
    obtain ⟨i,T,e,_⟩ := min_item (B:=D) (by omega)
    rw [e,Multiset.card_cons] at h two
    obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
    have h₁ := cost_small (c:=c) (small i (by rw [e];simp))
    have h₂ := cost_small (c:=c) (small j (by rw [e];simp))
    have eq : D = i ::ₘ j ::ₘ 0 := e
    rw [eq,charge_cons,charge_cons,map_zero] at big
    omega
  have ex : ∃ g ∈ D, s ≤ 2*g+1 := by
    by_contra! h
    have rawd : charge (price c s true) D = charge raw D := by
      apply price_eq
      intro i hi
      rw [price,if_neg (not_le_of_gt (small i hi)),if_neg (by have := h i hi;omega)]
    rw [rawd] at big
    have := three_bound pos tight three
    omega
  obtain ⟨g,hg,lg⟩ := ex
  obtain ⟨R,e⟩ := Multiset.exists_cons_of_mem hg
  have gs := small g hg
  have pg := pos g hg
  have pr : Pos R := (pos_cons.mp (e ▸ pos : Pos (g ::ₘ R))).2
  have card : R.card = 2 := by
    rw [e,Multiset.card_cons] at three
    by_contra ne
    rw [e] at big tight
    have := second_many sc pg pr lg gs tight (by omega)
    omega
  obtain ⟨y,T,ey,lo⟩ := min_item (B:=R) (by omega)
  rw [ey,Multiset.card_cons] at card
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
  have py := pr y (by rw [ey];simp)
  have yx := lo x (by rw [ey];simp)
  have xy := tight g _ e
  rw [ey,Multiset.sum_cons,Multiset.sum_singleton] at xy
  have gx := tight y (g ::ₘ {x}) (by rw [e,ey,Multiset.cons_swap])
  rw [Multiset.sum_cons,Multiset.sum_singleton] at gx
  have eq : D = g ::ₘ x ::ₘ y ::ₘ 0 := by
    rw [e,ey]; change g ::ₘ y ::ₘ x ::ₘ 0 = _; rw [Multiset.cons_swap y x]
  refine ⟨g,x,y,eq,py,yx,gs,lg,gx,by omega,?_⟩
  by_cases hi : s ≤ 2*x+1
  · omega
  rw [eq,charge_cons,charge_cons,charge_cons,map_zero] at big
  have g3 := cost_small (c:=c) gs
  have ex : price c s true x = 4*x+2 := by
    rw [price,if_neg (by omega),if_neg (by omega),raw]
  have ey : price c s true y = 4*y+2 := by
    rw [price,if_neg (by omega),if_neg (by omega),raw]
  omega

end Savings
