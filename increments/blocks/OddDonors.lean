import OddBounds
namespace Savings.Odd

variable {s i : ℕ} {B : Bag}

lemma small_sum {u : Bool} (hs : 128 ≤ s) (tight : Tight s B) (pos : Pos B)
    (cap : weight B < 2*s) (many : 3 ≤ B.card)
    (bounds : ∀ i ∈ B, fee s u i ≤ raw i + extra s i)
    (avoid : ∃ i ∈ B, i ≠ s/2) :
    charge (fee s u) B ≤ 6*s-2 := by
  apply le_trans (cost_split bounds)
  by_cases hit : ∃ i ∈ B, s ≤ 3*i ∧ 12*i ≤ 5*s
  · exact bumped hs tight pos many hit
  · have e : charge (extra s) B = 0 := by
      have z (i) (hi : i ∈ B) : extra s i = 0 :=
        if_neg fun w => hit ⟨i,hi,w⟩
      change (B.map (extra s)).sum = 0
      rw [Multiset.map_congr (t:=B) (g:=fun _ => (0:ℕ)) rfl z]
      simp [Multiset.sum_replicate]
    rw [e,add_zero]
    exact raw_strict pos tight many cap avoid

lemma flat_mid (hs : 128 ≤ s) (tight : Tight s B)
    (flat : ∀ i ∈ B, i=s/2) (many : 3 ≤ B.card) :
    charge (fee s false) B ≤ 6*s-2 := by
  obtain ⟨a,R,e,low⟩ := min_item (B:=B) (by omega)
  have eq := flat a (by rw [e];simp)
  have lower := card_cost (B:=R) (a:=s/2)
    (fun i hi => (flat i (by rw [e];simp [hi])).ge)
  have b := tight _ _ e
  have card : B.card ≤ 3 := by
    by_contra! bad
    rw [e,Multiset.card_cons] at bad
    have := Nat.mul_le_mul_left (s/2) (show 3 ≤ R.card by omega)
    omega
  have f : charge (fee s false) B = B.card * (4*(s/2)-2) := by
    clear many e card tight low
    induction B using Multiset.induction_on with
    | empty => simp
    | cons i U ih =>
      have eq := flat i (by simp)
      have el := ih (fun j hj => flat j (by simp [hj]))
      rw [charge_cons,Multiset.card_cons,el,Nat.succ_mul U.card,eq,fee,if_neg (by omega),if_neg (by omega)]
      simp only [Bool.false_eq_true,if_false,if_true,raw]; omega
  have := Nat.mul_le_mul_right (4*(s/2)-2) card
  omega

lemma first_le (sm : i < s) : fee s false i ≤ raw i + extra s i := by
  rw [fee,if_neg (by omega)]
  simp only [Bool.false_eq_true,if_false]
  split_ifs <;> omega

lemma first (hs : 128 ≤ s) (pos : Pos B) (tight : Tight s B) (cap : weight B < 2*s)
    (big : 6*s-2 < charge (fee s false) B) :
    ∃ p q : ℕ, B = {p,q} ∧ s/2 < p ∧ p ≤ q ∧ q < s ∧ 3*s ≤ 4*q+2 ∧ p+1 < s := by
  have two : 2 ≤ B.card := by
    by_contra! tiny
    induction B using Multiset.induction_on with
    | empty => simp at big
    | cons a B _ =>
      rw [Multiset.card_cons] at tiny
      have z := Multiset.card_eq_zero.mp (show B.card=0 by omega)
      rw [charge_cons,z,map_zero] at big
      unfold fee raw extra at big
      split_ifs at big <;> omega
  have small := other_small tight two pos
  have count : B.card = 2 := by
    by_contra! ne
    by_cases avoid : ∃ i ∈ B, i ≠ s/2
    · exact (not_le_of_gt big) (small_sum hs tight pos cap (by omega)
        (fun i hi => first_le (small i hi)) avoid)
    · push Not at avoid
      exact (not_le_of_gt big) (flat_mid hs tight avoid (by omega))
  obtain ⟨p,R,e,lo⟩ := min_item (B:=B) (by omega)
  rw [e,Multiset.card_cons] at count
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
  have pq := lo q (by rw [e];simp)
  have qs := small q (by rw [e];simp)
  have eq : B = p ::ₘ q ::ₘ 0 := e
  rw [eq,charge_cons,charge_cons,map_zero] at big
  simp only [weight,eq,Multiset.sum_cons,Multiset.sum_zero,Multiset.card_cons,Multiset.card_zero] at cap
  have bound (j : ℕ) (hj : j < s) : fee s false j ≤ 4*j+10 := by
    have h := first_le (s:=s) hj
    unfold raw extra at h; split_ifs at h <;> omega
  have fp := bound p (by omega)
  have fq := bound q qs
  have near (i : ℕ) (sm : i < s) (hi : 5*s < 12*i) :
      fee s false i ≤ 4*i+2 ∧ (i=s/2 → fee s false i ≤ 4*i-2) := by
    rw [fee,if_neg (by omega)]
    simp only [Bool.false_eq_true,if_false,raw,extra]
    split_ifs <;> omega
  have l := near p (by omega) (by omega)
  have r := near q qs (by omega)
  exact ⟨p,q,e,by omega,pq,qs,by omega,by omega⟩
end Savings.Odd
