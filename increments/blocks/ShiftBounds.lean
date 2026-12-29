import ShiftPrice
namespace Savings.Shift
variable {s b i : ℕ} {B : Bag}

lemma above (pb : 1 ≤ b) (hs : 20*b ≤ s) (u : Bool) (sm : i<s)
    (hi : 4*b ≤ i) : fee s b u i + 2*b ≤ 6*i := by
  unfold fee bump raw cut; split_ifs <;> omega

lemma six (pb : 1 ≤ b) (hs : 20*b ≤ s) (u : Bool) (sm : i<s)
    (pi : 1 ≤ i) : fee s b u i ≤ 6*i := by
  by_cases high : 4*b ≤ i
  · have := above pb hs u sm high;omega
  rw [low (by unfold cut;omega)]
  unfold raw bump;split_ifs <;> omega

lemma small_eq (pb : 1 ≤ b) (hs : 20*b ≤ s) (u : Bool) (sm : i<4*b) :
    fee s b u i = raw i := by
  rw [low (by unfold cut;omega),bump]
  split_ifs <;> omega

lemma small_row (pb : 1 ≤ b) (hs : 20*b ≤ s) (u : Bool)
    (pos : Pos B) (le : B.sum ≤ s) (cap : weight B+b ≤ 2*s)
    (sm : ∀ i ∈ B, i<s) :
    charge (fee s b u) B + 2*b + (s-B.sum) ≤ 6*s := by
  by_cases hit : ∃ i ∈ B, 4*b ≤ i
  · obtain ⟨i,hi,big⟩ := hit
    obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hi
    have h : charge (fee s b u) T ≤ 6*T.sum := by
      apply sum_bound
      intro j hj
      have hj' : j ∈ B := by rw [e];simp [hj]
      exact six pb hs u (sm j hj') (pos j hj')
    have t := above pb hs u (sm i hi) big
    rw [e,Multiset.sum_cons] at le
    rw [e,charge_cons,Multiset.sum_cons]
    omega
  · push Not at hit
    rw [price_eq (g:=raw) (fun i hi => small_eq pb hs u (hit i hi)),raw_total]
    unfold weight at cap;omega

lemma bad_cost (hs : 20*b ≤ s) (pb : 1 ≤ b) (u : Bool)
    (pos : Pos B) (bad : B.sum < s) (cap : weight B+b ≤ 2*s) :
    charge (fee s b u) B < 6*s-2*b := by
  have sm (i) (hi : i ∈ B) : i<s := by
    obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hi
    rw [e,Multiset.sum_cons] at bad;omega
  have := small_row pb hs u pos bad.le cap sm
  omega

lemma first_cap (pb : 1 ≤ b) (hs : 20*b ≤ s) (sm : i<s) :
    fee s b false i ≤ raw i + 2*b + 1 := by
  by_cases lo : i < cut s b
  · rw [low lo,if_neg (by simp),bump];split <;> omega
  rw [fee,if_neg (by omega),if_neg lo,if_neg (by simp),raw]
  unfold cut at *;split <;> omega

lemma below (pb : 1 ≤ b) (hs : 20*b ≤ s) (sm : i < cut s b) :
    fee s b false i ≤ 2*s-4*b ∧ fee s b false i ≤ 4*i+2+2*b := by
  rw [low sm]
  unfold bump raw; unfold cut at *
  split_ifs <;> omega

lemma triple (pb : 1 ≤ b) (hs : 20*b ≤ s) {a j k : ℕ}
    (jk : j+k<s) (ak : a+k<s) (aj : a+j<s) :
    fee s b false a + fee s b false j + fee s b false k ≤ 6*s-2*b := by
  have far (x y z : ℕ) (ex : s ≤ x+cut s b) (xy : x+y<s) (xz : x+z<s) :
      fee s b false x + fee s b false y + fee s b false z ≤ 6*s-2*b := by
    have yy := below (i:=y) pb hs (by omega)
    have zz := below (i:=z) pb hs (by omega)
    rw [fee,if_neg (by omega),if_neg (by unfold cut at *;omega),if_neg (by simp),
      if_neg (by omega),raw]
    omega
  have near (x : ℕ) (ex : x+cut s b<s) : fee s b false x ≤ 2*s-2*b+1 := by
    by_cases lo : x < cut s b
    · have := below pb hs lo;omega
    rw [fee,if_neg (by omega),if_neg lo,if_neg (by simp),if_pos ex]
  by_cases a1 : s ≤ a+cut s b
  · exact far a j k a1 aj ak
  by_cases j1 : s ≤ j+cut s b
  · have := far j a k j1 (by omega) jk;omega
  by_cases k1 : s ≤ k+cut s b
  · have := far k a j k1 (by omega) (by omega);omega
  have := near a (by omega)
  have := near j (by omega)
  have := near k (by omega)
  omega

lemma per_item (pb : 1 ≤ b) (hs : 20*b ≤ s) (sm : i<s) :
    2*fee s b false i ≤ 9*i+4 := by
  by_cases lo : i<cut s b
  · rw [low lo]
    unfold bump raw;split_ifs <;> omega
  have := first_cap pb hs sm
  unfold raw at this; unfold cut at lo;omega

lemma many (pb : 1 ≤ b) (hs : 20*b ≤ s)
    (pos : Pos B) (tight : Tight s B) (cap : weight B+b ≤ 2*s)
    (cnt : 3 ≤ B.card) : charge (fee s b false) B ≤ 6*s-2*b := by
  have sm := other_small tight (by omega) pos
  obtain ⟨a,R,e,lo⟩ := min_item (B:=B) (by omega)
  have pa := pos a (by rw [e];simp)
  have t := tight a R e
  have low (j) (hj : j ∈ R) := lo j (by rw [e];simp [hj])
  have l := card_cost low
  have rel : B.sum = a+R.sum ∧ B.card=R.card+1 := by simp [e]
  by_cases one : a = 1
  · have := small_row pb hs false pos (by omega) cap sm;omega
  by_cases tri : R.card = 2
  · obtain ⟨j,T,ej,_⟩ := min_item (B:=R) (by omega)
    rw [ej,Multiset.card_cons] at tri
    obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show T.card=1 by omega)
    have jk : j+k<s := by rw [ej,Multiset.sum_cons,Multiset.sum_singleton] at t;omega
    have ak := tight j (a ::ₘ {k}) (by rw [e,ej,Multiset.cons_swap])
    have aj : a+j<s := by have := low k (by rw [ej];simp);omega
    rw [Multiset.sum_cons,Multiset.sum_singleton] at ak
    have eq : B = a ::ₘ j ::ₘ k ::ₘ 0 := by rw [e,ej];rfl
    simp only [eq,charge_cons,map_zero,add_zero,← add_assoc]
    exact triple pb hs jk ak aj
  have r3 : 3 ≤ R.card := by omega
  have a3 := Nat.mul_le_mul_left a r3
  by_cases four : R.card = 3
  · have ar := below (i:=a) pb hs (by unfold cut;omega)
    have boundR (X : Bag) (v : ℕ) (h : ∀ i ∈ X, fee s b false i ≤ 4*i+v) :
        charge (fee s b false) X ≤ 4*X.sum+v*X.card := by
      induction X using Multiset.induction_on with
      | empty => simp
      | cons i T ih =>
        have := h i (by simp)
        have := ih (fun j hj => h j (by simp [hj]))
        rw [charge_cons,Multiset.sum_cons,Multiset.card_cons,Nat.mul_succ]
        omega
    rw [e,charge_cons]
    by_cases lowR : ∀ i ∈ R, i<cut s b
    · have r := boundR R (2*b+2) fun i hi => by have := below pb hs (lowR i hi);omega
      rw [four,Nat.mul_comm (2*b+2) 3] at r
      omega
    · push Not at lowR
      obtain ⟨j,hj,big⟩ := lowR
      have r := boundR R (2*b+3) fun i hi => by
        have := first_cap pb hs (sm i (by rw [e];simp [hi]))
        unfold raw at this;omega
      rw [four,Nat.mul_comm (2*b+3) 3] at r
      obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hj
      have u := card_cost (B:=U) (a:=a) fun i hi => low _ (by rw [eu];simp [hi])
      rw [eu,Multiset.card_cons] at four
      rw [show U.card=2 by omega,Nat.mul_comm a 2] at u
      have eq : R.sum=j+U.sum := by rw [eu,Multiset.sum_cons]
      unfold cut at big;omega
  have all (X : Bag) (h : ∀ i ∈ X, i<s) : 2*charge (fee s b false) X ≤ 9*X.sum+4*X.card := by
    induction X using Multiset.induction_on with
    | empty => simp
    | cons i T ih =>
      have := per_item pb hs (h i (by simp))
      have := ih (fun j hj => h j (by simp [hj]))
      rw [charge_cons,Multiset.sum_cons,Multiset.card_cons]
      omega
  have pay := all B sm
  have a4 := Nat.mul_le_mul_left a (show 4 ≤ R.card by omega)
  have al : 4*a+2*R.card ≤ R.sum+8 := by
    have r := Nat.mul_le_mul_left (a-2) (show 4 ≤ R.card by omega)
    have e' := congrArg (fun z => z*R.card) (show a-2+2=a by omega)
    change (a-2+2)*R.card = _ at e'
    rw [Nat.add_mul] at e'
    omega
  omega

lemma pair (pb : 1 ≤ b) (hs : 20*b ≤ s)
    (pos : Pos B) (tight : Tight s B) (cap : weight B+b ≤ 2*s)
    (big : 6*s-2*b < charge (fee s b false) B) :
    ∃ p q : ℕ, B = {p,q} ∧ s ≤ p+cut s b ∧ p ≤ q ∧ q < s ∧
      3*s ≤ 4*q+b+2 ∧ 2*p+2+b ≤ 2*s := by
  have two : 2 ≤ B.card := by
    by_contra! tiny
    induction B using Multiset.induction_on with
    | empty => simp at big
    | cons a B _ =>
      rw [Multiset.card_cons] at tiny
      have z := Multiset.card_eq_zero.mp (show B.card=0 by omega)
      rw [charge_cons,z,map_zero] at big
      by_cases sm : a < s
      · have := six pb hs false sm (pos a (by simp))
        have := first_cap pb hs sm
        unfold raw at *;omega
      · rw [fee,if_pos (by omega)] at big;omega
  have small := other_small tight two pos
  have count : B.card=2 := by
    by_contra ne
    exact (not_le_of_gt big) (many pb hs pos tight cap (by omega))
  obtain ⟨p,R,e,lo⟩ := min_item (B:=B) (by omega)
  rw [e,Multiset.card_cons] at count
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
  have pq := lo q (by rw [e];simp)
  have qs := small q (by rw [e];simp)
  have eq : B = p ::ₘ q ::ₘ 0 := e
  rw [eq,charge_cons,charge_cons,map_zero] at big
  simp only [weight,eq,Multiset.sum_cons,Multiset.sum_zero,Multiset.card_cons,Multiset.card_zero] at cap
  have near (i) (lo : i+cut s b < s) : fee s b false i ≤ 2*s-2*b+1 := by
    by_cases h : i<cut s b
    · have := below pb hs h;omega
    rw [fee,if_neg (by omega),if_neg h,if_neg (by simp),if_pos lo]
  have far (i) (hi : i<s) (h : s ≤ i+cut s b) : fee s b false i = 4*i+2 := by
    rw [fee,if_neg (by omega),if_neg (by unfold cut at *;omega),if_neg (by simp),if_neg (by omega),raw]
  have qp : s ≤ q+cut s b := by
    by_contra! h
    have := near q h
    have := near p (by omega)
    omega
  rw [far q qs qp] at big
  have pp : s ≤ p+cut s b := by
    by_contra! h
    have := near p h;omega
  rw [far p (by omega) pp] at big
  exact ⟨p,q,e,pp,pq,qs,by omega,by omega⟩

end Savings.Shift
