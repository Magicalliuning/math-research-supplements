import LinearPrice
import OddBounds
namespace Savings.Linear
variable {s b i : ℕ} {B : Bag}

lemma scale_bonus (s b : ℕ) (B : Bag) :
    (3*s)*charge (bonus s b) B ≤ (70*b)*B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons i B ih =>
    have le : (3*s)*bonus s b i ≤ (70*b)*i := by
      unfold bonus
      split
      next h => nlinarith only [Nat.mul_le_mul_left (7*b) h.1]
      next => simp
    rw [charge_cons,Multiset.sum_cons,Nat.mul_add (3*s),Nat.mul_add (70*b)]
    omega

lemma bonus_cap (hs : 64*b ≤ s) (pb : 1 ≤ b) (bs : 2*B.sum ≤ 3*s) :
    charge (bonus s b) B ≤ 35*b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*s by omega)
  nlinarith only [scale_bonus s b B, Nat.mul_le_mul_left (35*b) bs]

lemma half_cap (hs : 64*b ≤ s) (pb : 1 ≤ b) (bs : 2*B.sum ≤ s) :
    charge (bonus s b) B ≤ 12*b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*s by omega)
  nlinarith only [scale_bonus s b B, Nat.mul_le_mul_left (35*b) bs, Nat.zero_le (b*s)]

lemma bonus_card (s b : ℕ) (B : Bag) : charge (bonus s b) B ≤ (7*b)*B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons i B ih =>
    rw [charge_cons,Multiset.card_cons,Nat.mul_succ]
    have := bonus_small s b i
    omega

lemma upper {f : ℕ → ℕ} (bounds : ∀ i ∈ B, f i ≤ base s b i) :
    charge f B ≤ 4*B.sum+2*B.card + charge (bonus s b) B := by
  have h := Savings.bound bounds
  change ((B.map (fun i => raw i + bonus s b i)).sum) ≥ _ at h
  rw [Multiset.sum_map_add] at h
  rw [← raw_total]
  exact h

lemma upper_low {u : Bool} (sm : i < s) (lo : u = false ∨ i < s/2) :
    costAt s b u i ≤ base s b i := by
  have ne : ¬ (u=true ∧ s/2 ≤ i) := by
    rcases lo with e|e
    · simp [e]
    · omega
  rw [costAt,if_neg (by omega),if_neg ne];omega

lemma second_cap (hs : 64*b ≤ s) (pb : 1 ≤ b) (sm : i < s) :
    costAt s b true i ≤ 3*s-b := by
  by_cases lo : i < s/2
  · have h := upper_low (b:=b) (u:=true) sm (.inr lo)
    have := bonus_small s b i
    unfold base raw at h;omega
  · rw [costAt,if_neg (by omega),if_pos ⟨rfl,by omega⟩];omega

lemma cost_max (hs : 64*b ≤ s) (pb : 1 ≤ b) (u : Bool)
    (pi : 1 ≤ i) (sm : i < s) : costAt s b u i ≤ 6*i := by
  rw [costAt,if_neg (by omega)]
  split
  · omega
  · have := bonus_small s b i
    unfold base raw
    by_cases low : 10*i < 3*s
    · rw [bonus_zero (.inl low)];omega
    omega

lemma hit_slack (hs : 64*b ≤ s) (pb : 1 ≤ b)
    (pos : Pos B) (bd : B.sum < s) (hit : ∃ i ∈ B, 3*s ≤ 10*i ∧ 5*i ≤ 2*s) :
    4*B.sum+2*B.card + charge (bonus s b) B < 6*s-2*b := by
  have ce := bonus_cap hs pb (B:=B) (by omega)
  obtain ⟨w,hw,sw,_⟩ := hit
  obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hw
  have := (pos_cons.mp (e ▸ pos : Pos (w ::ₘ T))).2.le
  have e1 : B.sum = w+T.sum ∧ B.card=T.card+1 := by simp [e]
  omega

lemma no_bonus (miss : ¬∃ i ∈ B, 3*s ≤ 10*i ∧ 5*i ≤ 2*s) :
    charge (bonus s b) B = 0 := by
  change (B.map (bonus s b)).sum = 0
  have z (i) (hi : i ∈ B) : bonus s b i = 0 := by
    rw [bonus,if_neg (fun h => miss ⟨i,hi,h⟩)]
  rw [Multiset.map_congr (t:=B) (g:=fun _ => (0:ℕ)) rfl z]
  simp [Multiset.sum_replicate]

lemma bad_cost (hs : 64*b ≤ s) (pb : 1 ≤ b) (u : Bool)
    (pos : Pos B) (bad : B.sum < s) (cap : weight B+b ≤ 2*s) :
    charge (costAt s b u) B < 6*s-2*b := by
  by_cases exp : ∃ i ∈ B, u=true ∧ s/2 ≤ i
  · obtain ⟨i,hi,hu,lg⟩ := exp
    obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hi
    rw [e,Multiset.sum_cons] at bad
    have po := (pos_cons.mp (e ▸ pos : Pos (i ::ₘ T))).2
    have hb : charge (costAt s b u) T ≤ 6*T.sum := by
      apply sum_bound
      intro j hj
      obtain ⟨R,er⟩ := Multiset.exists_cons_of_mem hj
      have t := po j hj
      rw [er,Multiset.sum_cons] at bad
      exact cost_max hs pb u t (by omega)
    rw [e,charge_cons,costAt,if_neg (by omega),if_pos ⟨hu,lg⟩]
    omega
  · have ub (i) (hi : i ∈ B) : costAt s b u i ≤ base s b i := by
      have sm : i < s := by
        obtain ⟨T,e⟩ := Multiset.exists_cons_of_mem hi
        rw [e,Multiset.sum_cons] at bad;omega
      apply upper_low sm
      by_cases un : u=true
      · exact .inr (lt_of_not_ge (fun h => exp ⟨i,hi,un,h⟩))
      · left; cases u <;> simp_all
    have h := upper ub
    by_cases hit : ∃ i ∈ B, 3*s ≤ 10*i ∧ 5*i ≤ 2*s
    · exact lt_of_le_of_lt h (hit_slack hs pb pos bad hit)
    rw [no_bonus hit] at h
    unfold weight at cap;omega
end Savings.Linear
