import LinearBounds
namespace Savings.Linear
variable {s b : ℕ} {B : Bag}

lemma tight_low {u : Bool} (pb : 1 ≤ b) (hs : 64*b ≤ s)
    (pos : Pos B) (tight : Tight s B) (many : 3 ≤ B.card)
    (cap : weight B+b ≤ 2*s) (lo : ∀ i ∈ B, u=false ∨ i < s/2) :
    charge (costAt s b u) B ≤ 6*s-2*b := by
  have sm := other_small tight (by omega) pos
  have le (i) (hi : i ∈ B) := upper_low (b:=b) (sm i hi) (lo i hi)
  have bd := upper le
  have max := bonus_cap hs pb (Odd.tight_range tight many).1
  obtain ⟨a,R,e,min⟩ := min_item (B:=B) (by omega)
  have pa := pos a (by rw [e];simp)
  have t := tight a R e
  have l := card_cost (B:=R) (a:=a) (fun i hi => min i (by rw [e];simp [hi]))
  have rel : B.sum = a+R.sum ∧ B.card=R.card+1 := by simp [e]
  have prod := Nat.mul_le_mul_left a (show 2 ≤ R.card by omega)
  unfold weight at cap
  have large_min (ra : 3 ≤ R.card) (a2 : 2 ≤ a) :
      4*B.sum+2*B.card+charge (bonus s b) B ≤ 6*s-2*b := by
    have prod1 := Nat.mul_le_mul_left a ra
    have prod2 := Nat.mul_le_mul_left (a-2) ra
    have fact := congrArg (fun z => z*R.card) (show a-2+2=a by omega)
    change (a-2+2)*R.card=a*R.card at fact
    rw [Nat.add_mul] at fact
    omega
  by_cases hit : ∃ i ∈ B, 3*s ≤ 10*i ∧ 5*i ≤ 2*s
  · obtain ⟨w,hw,ws,sw⟩ := hit
    have aw := min w hw
    by_cases tri : R.card=2
    · have n := bonus_card s b B
      rw [show B.card=3 by omega, Nat.mul_comm (7*b) 3] at n
      omega
    by_cases pa : 2 ≤ a
    · exact bd.trans (large_min (by omega) pa)
    obtain ⟨U,eu⟩ := Multiset.exists_cons_of_mem hw
    have pp := pos
    rw [eu,pos_cons] at pp
    have eq : B.sum = w+U.sum ∧ B.card = U.card+1 := by simp [eu]
    have := pp.2.le
    have smallcap : charge (bonus s b) B ≤ 24*b := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*s by omega)
      nlinarith only [scale_bonus s b B, Nat.mul_le_mul_left (70*b) (show B.sum ≤ s by omega),
        Nat.zero_le (b*s)]
    omega
  rw [no_bonus hit] at bd
  by_cases mid : s ≤ 2*a+2*b
  · have ha : a ∈ B := by rw [e];simp
    have fee : costAt s b u a + 2*b ≤ raw a := by
      have neg : ¬(u=true ∧ s/2 ≤ a) := by
        rcases lo a ha with f|f
        · simp [f]
        · omega
      rw [costAt,if_neg (by omega),if_neg neg,base,bonus_zero (by omega),
        edge,if_pos (by omega),raw]
      omega
    have all (i) (hi : i ∈ R) : costAt s b u i ≤ raw i := by
      have mem : i ∈ B := by rw [e];simp [hi]
      have l := le i mem
      have ex : 10*i < 3*s ∨ 2*s < 5*i := by
        by_contra! bad
        exact hit ⟨i,mem,bad⟩
      rw [base,bonus_zero ex] at l
      exact l
    have rest := Savings.bound all
    have price := three_bound pos tight many
    rw [e,charge_cons] at price ⊢
    omega
  · by_cases tri : R.card = 2
    · omega
    by_cases one : a = 1
    · omega
    exact bd.trans (by have := large_min (by omega) (by omega); rw [no_bonus hit] at this; exact this)

lemma pair {s b : ℕ} (pb : 1 ≤ b) (hs : 64*b ≤ s)
    (pos : Pos B) (tight : Tight s B) (cap : weight B+b ≤ 2*s)
    (big : 6*s-2*b < charge (costAt s b false) B) :
    ∃ p q : ℕ, B = {p,q} ∧ s ≤ 2*p ∧ p ≤ q ∧ q < s ∧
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
      · have h := upper_low (b:=b) (u:=false) sm (.inl rfl)
        have := bonus_small s b a
        unfold base raw at h;omega
      · rw [costAt,if_pos (by omega)] at big;omega
  have small := other_small tight two pos
  have count : B.card = 2 := by
    by_contra! ne
    exact (not_le_of_gt big) (tight_low pb hs pos tight (by omega) cap (fun i _ => .inl rfl))
  obtain ⟨p,R,e,lo⟩ := min_item (B:=B) (by omega)
  rw [e,Multiset.card_cons] at count
  obtain ⟨q,rfl⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
  have pq := lo q (by rw [e];simp)
  have qs := small q (by rw [e];simp)
  have eq : B = p ::ₘ q ::ₘ 0 := e
  rw [eq,charge_cons,charge_cons,map_zero] at big
  simp only [weight,eq,Multiset.sum_cons,Multiset.sum_zero,Multiset.card_cons,Multiset.card_zero] at cap
  have bound (j : ℕ) (hj : j < s) : costAt s b false j ≤ 4*j+2+7*b := by
    have h := upper_low (b:=b) (u:=false) hj (.inl rfl)
    have := bonus_small s b j
    unfold base raw at h;omega
  have fp := bound p (by omega)
  have fq := bound q qs
  have near (i : ℕ) (sm : i < s) (hi : 2*s < 5*i) :
      costAt s b false i ≤ 4*i+2 ∧
      (s ≤ 2*i+2*b → 2*i < s → costAt s b false i ≤ 4*i+2-2*b) := by
    rw [costAt,if_neg (by omega),if_neg (by simp),base,bonus_zero (by omega),raw,edge]
    split_ifs <;> omega
  have l := near p (by omega) (by omega)
  have r := near q qs (by omega)
  exact ⟨p,q,e,by omega,pq,qs,by omega,by omega⟩

end Savings.Linear
