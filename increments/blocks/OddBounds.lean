import OddPrice
namespace Savings.Odd
open Finset
variable {s i : ℕ} {B : Bag}

lemma extra_cost (s : ℕ) (B : Bag) : s * charge (extra s) B ≤ 24 * B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons i B ih =>
    have le : s*extra s i ≤ 24*i := by
      unfold extra; split_ifs <;> omega
    rw [charge_cons,Multiset.sum_cons,Nat.mul_add]
    omega

lemma extra_limit (hs : 128 ≤ s) (bs : 2*B.sum ≤ 3*s) :
    charge (extra s) B ≤ 36 := by
  have := extra_cost s B
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
  omega

lemma cost_split {f : ℕ → ℕ} (bound : ∀ v ∈ B, f v ≤ raw v + extra s v) :
    charge f B ≤ 4*B.sum+2*B.card + charge (extra s) B := by
  have h := Savings.bound bound
  change ((B.map (fun v => raw v + extra s v)).sum) ≥ _ at h
  rw [Multiset.sum_map_add] at h
  rw [← raw_total]
  exact h

lemma all_low (u : Bool) (lo : i < s/2) :
    fee s u i = raw i + extra s i := by
  rw [fee,if_neg (by omega),if_pos lo]

lemma high_fee (hs : 128 ≤ s) (sm : i < s) : fee s true i ≤ 3*s-1 := by
  rw [fee,if_neg (by omega)]
  split
  · unfold raw extra; split_ifs <;> omega
  · rw [if_pos rfl]; omega

lemma controlled (hs : 128 ≤ s) (u : Bool) (pos : Pos B) (bad : B.sum < s) :
    charge (fee s u) B < 6*s-2 := by
  have h : charge (fee s u) B ≤ 6*B.sum := by
    apply sum_bound
    intro i hi
    have pi := pos i hi
    obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hi
    rw [e,Multiset.sum_cons] at bad
    rw [fee,if_neg (by omega)]
    unfold raw extra; split_ifs <;> omega
  omega

lemma tight_range (tight : Tight s B) (many : 3 ≤ B.card) :
    2*B.sum ≤ 3*s ∧ ∀ z ∈ B, z < s := by
  obtain ⟨a,R,e,low⟩ := min_item (B:=B) (by omega)
  have b := tight a R e
  have card := many
  rw [e,Multiset.card_cons] at card
  have l := card_cost (B:=R) (a:=a) (fun i hi => low i (by rw [e]; simp [hi]))
  constructor
  · rw [e,Multiset.sum_cons]
    have := Nat.mul_le_mul_left a (show 2 ≤ R.card by omega)
    omega
  · intro z hz
    obtain ⟨U,h⟩ := Multiset.exists_cons_of_mem hz
    rw [h,Multiset.card_cons] at many
    obtain ⟨i,T,et,_⟩ := min_item (B:=U) (by omega)
    have v := tight i (z ::ₘ T) (by rw [h,et,Multiset.cons_swap])
    rw [Multiset.sum_cons] at v
    omega

lemma raw_strict (pos : Pos B) (tight : Tight s B) (many : 3 ≤ B.card)
    (cap : weight B < 2*s) (avoid : ∃ i ∈ B, i ≠ s/2) :
    4*B.sum+2*B.card ≤ 6*s-2 := by
  obtain ⟨a,R,e,low⟩ := min_item (B:=B) (by omega)
  have pa := pos a (by rw [e];simp)
  have b := tight a R e
  have l := card_cost (B:=R) (a:=a) (fun i hi => low i (by rw [e];simp [hi]))
  unfold weight at cap
  rw [e,Multiset.card_cons,Multiset.sum_cons] at cap ⊢
  rw [e,Multiset.card_cons] at many
  by_cases one : a=1
  · subst a; omega
  by_cases tr : R.card = 2
  · rw [tr] at l
    by_contra! bad
    obtain ⟨i,hi,ne⟩ := avoid
    have ai := low i hi
    rw [e,Multiset.mem_cons] at hi
    rcases hi with rfl|hi
    · omega
    obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hi
    have uu := card_cost (B:=U) (a:=a) (fun j hj => low j (by rw [e,eu];simp [hj]))
    rw [eu,Multiset.card_cons] at tr
    rw [show U.card=1 by omega,mul_one] at uu
    rw [eu,Multiset.sum_cons,Multiset.card_cons] at bad
    rw [eu,Multiset.sum_cons] at b
    omega
  · have r3 : 3 ≤ R.card := by omega
    have l2 := Nat.mul_le_mul_left (a-1) r3
    have e1 : a-1+1 = a := by omega
    have p := congrArg (fun z => z*R.card) e1
    rw [Nat.add_mul,one_mul] at p
    omega

lemma bumped (hs : 128 ≤ s) (tight : Tight s B) (pos : Pos B) (many : 3 ≤ B.card)
    (hit : ∃ i ∈ B, s ≤ 3*i ∧ 12*i ≤ 5*s) :
    4*B.sum + 2*B.card + charge (extra s) B ≤ 6*s-2 := by
  have cap := extra_limit hs (tight_range tight many).1
  have ex : charge (extra s) B ≤ 8*B.card := by
    clear cap hit many tight pos
    induction B using Multiset.induction_on with
    | empty => simp
    | cons i T ih =>
      have ee : extra s i ≤ 8 := by unfold extra;split <;> omega
      rw [charge_cons,Multiset.card_cons]
      omega
  obtain ⟨a,R,e,lo⟩ := min_item (B:=B) (by omega)
  have b := tight a R e
  have l := card_cost (B:=R) (a:=a) (fun i hi => lo i (by rw [e];simp [hi]))
  obtain ⟨w,hw,ws,sw⟩ := hit
  have aw := lo w hw
  have card := many
  rw [e,Multiset.card_cons] at card
  have relations : B.sum = a+R.sum ∧ B.card = R.card+1 := by simp [e]
  by_cases tri : R.card = 2
  · omega
  have r3 : 3 ≤ R.card := by omega
  have ra := Nat.mul_le_mul_left a r3
  by_cases pa : 5 ≤ a
  · have := Nat.mul_le_mul_right R.card pa
    omega
  · obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hw
    have pp := pos
    rw [eu,pos_cons] at pp
    have eq : B.sum = w+U.sum ∧ B.card = U.card+1 := by simp [eu]
    have := pp.2.le
    omega
end Savings.Odd
