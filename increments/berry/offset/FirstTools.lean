import AllGates


-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The Bellman recursion and coordinate order are from R3 by JasonZhu314
-- and TommyMaHaoKun, via BerryLow by JonRad2001.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
noncomputable section

/-- The unresolved strip has an excess of less than one success and
at most one extra observation. Only the positive part needs comparison. -/
def Edge (r : ℝ) : Prop :=
  ∀ (m : ℕ) (A B : Arm), 0 < r → A.a=B.a+r → s A ≤ s B+1 →
    J m (D A) B ≤ J (m+1) A B

lemma first_shift (A B : Arm) (ord : s A ≤ s B) : G 0 (D A) B ≤ G 1 A B := by
  rcases le_or_gt (G 0 (D A) B) 0 with weak|high
  · have n := neg_mono_zero A B ord
    have d : -G 1 A B ≤ F 1 A B := le_max_left _ _
    rw [show F 0 (D A) B= -G 0 (D A) B from max_eq_left (neg_nonneg.mpr weak)] at n
    exact neg_le_neg_iff.mp (d.trans n)
  have w := neg_zero A B
  have c : p A/(s B+1) ≤ p A/(s A+1) :=
    div_le_div_of_nonneg_left (p_nonneg A) (add_pos (s_pos A) one_pos) (by linarith)
  have g : p B < p (D A) := sub_pos.mp (show p (D A)-p B > 0 by rwa [← G_zero])
  rw [max_eq_right (sub_nonpos.mpr (g.trans (pD_lt A)).le),zero_add] at w
  have u := mul_le_mul_of_nonneg_left (le_max_left (G 0 (W A) B) 0) (p_nonneg A)
  rw [G_succ,posAvg,J_eq 0 high.le]
  have pw : p A*(G 0 (W A) B-G 0 (D A) B) = p A/(s A+1) := by
    rw [G_zero,G_zero,sub_sub_sub_cancel_right,movePair,← mul_div_assoc,mul_one]
  unfold J
  linarith only [u,w,c,pw]

lemma one_ahead (m : ℕ) {A B : Arm} (win : B.a+1 ≤ A.a) (loss : A.b ≤ B.b) :
    J m (D A) B ≤ G (m+1) A B := by
  have h : 0 ≤ G m A (W B) := by
    rw [G_swap]
    exact neg_nonneg.mpr (G_bad _ win loss)
  have d : 0 ≤ G m A (D B) :=
    h.trans (G_anti m A (B:=D B) (C:=W B) (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right zero_le_one))
  rw [G_succ,negAvg,F_eq _ h,F_eq _ d,mul_zero,mul_zero,add_zero,sub_zero,posAvg]
  linarith only [mul_le_mul_of_nonneg_left (J_order m A B) (p_nonneg A)]

lemma advance {m : ℕ} {A B : Arm}
    (west : J m (D (W A)) B ≤ J (m+1) (W A) B)
    (down : J m (D (D A)) B ≤ J (m+1) (D A) B)
    (up : G m (D A) (W B) ≤ G (m+1) A (W B))
    (east : G m (D A) (D B) ≤ G (m+1) A (D B)) :
    G (m+1) (D A) B ≤ G (m+2) A B := by
  rw [G_succ m,G_succ (m+1)]
  apply sub_le_sub
  · exact avg_le (p_nonneg (D A)) (p_lt _).le (pD_lt A).le west down (J_order _ _ _)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg up)) (p_nonneg B))
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg east)) (q_nonneg B))

/-- Every real offset has just one possible fractional boundary.
The interior inequality is signed, including times when both values are negative. -/
theorem strip_shift {r : ℝ} (hr : 0 ≤ r) (small : r < 1) (edge : Edge r)
    (m : ℕ) (A B : Arm) (ord : s A ≤ s B) (inc : A.a ≤ B.a)
    (k : ℕ) (delta : A.a+k=B.a+r) : G m (D A) B ≤ G (m+1) A B := by
  induction m generalizing A B k with
  | zero => exact first_shift _ _ ord
  | succ m ih =>
    have up : G m (D A) (W B) ≤ G (m+1) A (W B) := by
      apply ih A (W B) (by rw [sW];linarith only [ord])
        (inc.trans (le_add_of_nonneg_right zero_le_one)) (k+1)
      rw [Nat.cast_succ]
      change _=B.a+1+r
      linarith only [delta]
    have east := ih A (D B) (by rw [sD];linarith only [ord]) inc k delta
    have down : J m (D (D A)) B ≤ J (m+1) (D A) B := by
      rcases le_total (s (D A)) (s B) with d|d
      · exact max_le_max_right _ (ih (D A) B d inc k delta)
      rw [sD] at d
      have b : B.b ≤ A.b+1+1 := by unfold s at d;linarith only [inc,d]
      exact max_le ((G_bad m (A:=D (D A)) (B:=B) inc b).trans (J_nonneg _ _ _))
        (J_nonneg _ _ _)
    refine advance ?_ down up east
    cases k with
    | zero =>
      rw [Nat.cast_zero] at delta
      have eq : A.a=B.a := by linarith only [delta,inc,hr]
      have low : A.b ≤ B.b := by unfold s at ord;linarith only [eq,ord]
      exact (one_ahead m (A:=W A) (B:=B)
        (show B.a+1 ≤ A.a+1 by linarith only [eq]) low).trans (le_max_left _ _)
    | succ k =>
      rw [Nat.cast_succ] at delta
      have e : (W A).a+k=B.a+r := by
        change A.a+1+k=B.a+r
        linarith only [delta]
      rcases le_or_gt (W A).a B.a with low|high
      · rcases le_total (s (W A)) (s B) with d|d
        · exact max_le_max_right _ (ih (W A) B d low k e)
        have loss : B.b ≤ (W A).b+1 := by unfold s at d;linarith only [low,d]
        exact max_le ((G_bad m (A:=D (W A)) (B:=B) low loss).trans (J_nonneg _ _ _))
          (J_nonneg _ _ _)
      have kz : k=0 := by
        by_contra ne
        have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        linarith only [e,high,one,small]
      rw [kz,Nat.cast_zero,add_zero] at e
      exact edge m (W A) B (by linarith only [high,e]) e
        (by rw [sW];linarith only [ord])

theorem integer_shift (m : ℕ) (A B : Arm) (ord : s A ≤ s B) (k : ℕ)
    (offset : A.a+k=B.a) : G m (D A) B ≤ G (m+1) A B := by
  have edge : Edge 0 := fun _ _ _ bad => (lt_irrefl _ bad).elim
  exact strip_shift (le_refl 0) zero_lt_one edge m A B ord
    (by linarith only [offset,Nat.cast_nonneg (α:=ℝ) k]) k (by rwa [add_zero])

lemma paid_of_shift {m : ℕ} {A B : Arm} (active : 0 < G m (D A) B)
    (good : G m (D A) B ≤ G (m+1) A B) :
    negAvg m A B ≤ p A*J m (W A) B := by
  rw [G_succ,posAvg,J_eq _ active.le] at good
  linarith only [good,mul_nonneg (p_nonneg A) active.le]

theorem integer_cost (m : ℕ) (A B : Arm) (k : ℕ) (offset : A.a+k=B.a)
    (active : 0 < G m (D A) B) : negAvg m A B ≤ p A*J m (W A) B := by
  have inc : A.a ≤ B.a := by linarith only [offset,Nat.cast_nonneg (α:=ℝ) k]
  have sep : A.b+1 < B.b := lt_of_not_ge fun h =>
    active.not_ge (G_bad m (A:=D A) (B:=B) inc h)
  exact paid_of_shift active (integer_shift m A B
    (by unfold s;linarith only [sep,inc]) k offset)

end
end BerryBuffer

#print axioms BerryBuffer.first_shift
#print axioms BerryBuffer.one_ahead
#print axioms BerryBuffer.strip_shift
#print axioms BerryBuffer.integer_shift
#print axioms BerryBuffer.integer_cost

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Retain the integer success count. The priors themselves are positive reals.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

variable {h : ℕ} {X Y B C : Arm} {i r : ℝ}

def SafeCounts (n : ℕ) (X Y : Arm) (r : ℝ) : Prop :=
  ∀ (m : ℕ) (B C : Arm) (i : ℝ), Axis (m+1) X Y B C i r →
    ∀ (k : ℕ), X.a+k=B.a → (m:ℝ)+1+i ≤ n →
    0 < G m (D Y) B → negAvg m Y B ≤ p Y * J m (W Y) B

theorem count_axis {n : ℕ} (o : Assignment X Y r) (safe : SafeCounts n X Y r)
    (e : Axis h X Y B C i r) (k : ℕ) (success : X.a+k=B.a) (limit : (h:ℝ)+i ≤ n) :
    J h C X ≤ J h B Y := by
  induction h generalizing B C i k with
  | zero =>
    unfold J
    rw [G_zero,G_zero,o.small,o.large]
    exact max_le_max_right _ (sub_le_sub (mean_order (e.order o) e.same e.above) le_rfl)
  | succ h ih =>
    rw [Nat.cast_succ] at limit
    have u := ih (e.won o) (k+1) (by
      change X.a+((k+1:ℕ):ℝ)=B.a+1
      rw [Nat.cast_succ,← add_assoc,success]) (by linarith only [limit])
    have d : J h (D C) X ≤ J h (D B) Y := by
      rcases le_or_gt r (lead r C) with stay|drop
      · exact ih (e.lost stay) k success (by linarith only [limit])
      exact max_le ((e.cross o drop).trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have pos : posAvg h C X ≤ posAvg h B Y :=
      avg_le (p_nonneg C) (p_lt C).le (mean_order (e.order o) e.same e.above) u d (J_order h B Y)
    have neg : p Y * F h B (W Y) ≤ negAvg h C X := by
      rw [o.large,← o.small]
      exact (mul_le_mul_of_nonneg_left (both_observed e o) (p_nonneg X)).trans (F_cost h C X)
    rcases le_or_gt (G h (D Y) B) 0 with nonpos|strict
    · have f : F h B (D Y) = 0 := by rw [F_swap,J,max_eq_right nonpos]
      have cost : negAvg h B Y ≤ negAvg h C X := by
        rw [negAvg,f,mul_zero,add_zero]
        exact neg
      apply max_le_max_right
      rw [G_succ,G_succ]
      exact sub_le_sub pos cost
    have cost := safe h B C i e k success limit strict
    rw [← F_swap h B (W Y),← gain_exchange] at cost
    have gone : G (h+1) C X ≤ 0 := by rw [G_succ];exact sub_nonpos.mpr (pos.trans (cost.trans neg))
    exact max_le (gone.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

theorem count_equal (n : ℕ) (o : Assignment X Y r) (safe : SafeCounts n X Y r)
    (len : r*n ≤ 2) : 0 ≤ G n X Y := by
  suffices all : ∀ h : ℕ, h ≤ n → 0 ≤ G h X Y from all n le_rfl
  intro h
  induction h with
  | zero => intro _; rw [G_zero,o.small,o.large,sub_self]
  | succ h ih =>
    intro le
    have v : 0 ≤ G h X (D Y) := (ih (by omega)).trans
      (G_anti h X (B:=D Y) (C:=Y) le_rfl (le_add_of_nonneg_right zero_le_one))
    have lim : (h:ℝ)+1 ≤ n := by exact_mod_cast le
    have e : Axis h X Y (W X) (W Y) 1 r := by
      refine ⟨sW X,sW Y,zero_le_one,?_,?_,?_,?_⟩
      · rw [win,win,o.left,o.right]
      · rw [win,o.right];linarith only [o.lt]
      · rw [win,o.right];linarith
      exact (mul_le_mul_of_nonneg_left lim o.pos.le).trans len
    have a := count_axis o safe e 1 (by change X.a+(1:ℕ)=X.a+1;rw [Nat.cast_one]) lim
    rw [G_succ,posAvg,negAvg,F_eq h v,mul_zero,add_zero,F_swap,o.small,o.large]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left a o.pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr o.lt.le) (J_nonneg _ _ _))))

/-- Match the mean by increasing only the failure count. This keeps
the success difference unchanged when strong induction starts again. -/
lemma lower_fixed {A B : Arm} (mean : p B ≤ p A) (inc : A.a ≤ B.a) :
    ∃ U : Arm, Assignment U B (p B) ∧ U.a=A.a ∧ A.b ≤ U.b := by
  have u : 0 < A.a/p B := div_pos A.ha (p_pos B)
  have l : s A ≤ A.a/p B := (le_div_iff₀ (p_pos B)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right mean (s_pos A).le,ps A])
  have o : A.a/p B ≤ s B := (div_le_iff₀ (p_pos B)).mpr
    (by linarith only [inc,ps B])
  have f : A.b ≤ A.a/p B-A.a := by unfold s at l;linarith only [l]
  let U : Arm := ⟨A.a,A.a/p B-A.a,A.ha,A.hb.trans_le f⟩
  have t : s U=A.a/p B := by change A.a+(A.a/p B-A.a)=_;ring
  have eq : p U=p B := by
    rw [p,t]
    change A.a/(A.a/p B)=_
    exact (div_eq_iff u.ne').mpr (by have := p_pos B; field_simp)
  exact ⟨U,⟨t.le.trans o,eq,rfl⟩,rfl,f⟩

lemma recover_index {z a b : ℝ} {j k : ℕ} (hz : z < 1)
    (eq : a+j+z=b) (less : a+k < b) : ∃ l : ℕ, a+k+l+z=b := by
  have le : k ≤ j := by
    by_contra! u
    have v : (j:ℝ)+1 ≤ k := by exact_mod_cast u
    linarith only [eq,hz,less,v]
  exact ⟨j-k,by rw [Nat.cast_sub le];linarith only [eq]⟩

lemma spend_index {z a b : ℝ} {j k : ℕ} (hz : 0 ≤ z)
    (eq : a+j+z=b) (le : b ≤ a+k) : ∃ l : ℕ, b+l=a+k+z := by
  have u : j ≤ k := by
    have v : (j:ℝ) ≤ k := by linarith only [eq,hz,le]
    exact_mod_cast v
  exact ⟨k-j,by rw [Nat.cast_sub u];linarith only [eq]⟩

theorem offset_low {z : ℝ} (hz : 0 ≤ z) (small : z < 1) (edge : Edge z)
    (n : ℕ) (X Y : Arm) (j : ℕ) (delta : X.a+j+z=Y.a)
    (mean : p Y ≤ p X) (len : p Y*n ≤ 2) : 0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y j with
  | h n ih =>
    have low : X.a ≤ Y.a := by linarith only [hz,delta,Nat.cast_nonneg (α:=ℝ) j]
    obtain ⟨U,o,u,v⟩ := lower_fixed mean low
    apply le_trans _ (G_mono n Y u.le v)
    apply count_equal n o _ len
    intro m B C i e k suc tim active
    have cmp := right_lead e o
    rw [u] at suc
    rcases le_or_gt Y.a B.a with inc|less
    · obtain ⟨l,q⟩ := spend_index (j:=j) (k:=k) hz delta (by rwa [suc])
      rw [suc] at q
      have mono : s Y ≤ s B := by
        have sep : Y.b+1 < B.b :=
          lt_of_not_ge fun h => active.not_ge (G_bad m (A:=D Y) (B:=B) inc h)
        unfold s
        linarith only [inc,sep]
      exact paid_of_shift active (strip_shift hz small edge m Y B mono inc l q)
    obtain ⟨l,q⟩ := recover_index (j:=j) (k:=k) small delta (by rwa [suc])
    rw [suc] at q
    have lt : m < n := by
      have w : (m:ℝ) < n := by linarith only [tim,e.count]
      exact_mod_cast w
    have bound := (mul_le_mul (pD_lt Y).le (show (m:ℝ) ≤ n by exact_mod_cast lt.le)
      (Nat.cast_nonneg _) (p_nonneg Y)).trans len
    have contradict := ih m lt B (D Y) l q ((pD_lt Y).le.trans cmp) bound
    rw [G_swap] at contradict
    exact (active.not_ge (neg_nonneg.mp contradict)).elim

theorem integer_low (n : ℕ) (a b c d : ℝ) (j : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (delta : a+j=c) (mean : c/(c+d) ≤ a/(a+b))
    (len : (n:ℝ)*(c/(c+d)) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have edge : Edge 0 := fun _ _ _ bad => (lt_irrefl _ bad).elim
  exact sub_nonneg.mp (offset_low (le_refl 0) zero_lt_one edge n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    j (by change a+j+0=c; rwa [add_zero]) mean (by rw [mul_comm];exact len))

theorem count_example :
    let a : ℝ := 3/2
    let b : ℝ := 49*a
    let c : ℝ := 5/2
    let d : ℝ := 49*c
    let n : ℕ := 100
    a/(a+b)=c/(c+d) ∧ a+b<c+d ∧ c+d+4<a+b+n ∧ (n:ℝ)*(c/(c+d))=2 ∧
    2 < (c-1)*(d+n-2) ∧ 2*c+8<n ∧
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,integer_low 100 _ _ _ _ 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end
end BerryBuffer
#print axioms BerryBuffer.count_axis
#print axioms BerryBuffer.lower_fixed
#print axioms BerryBuffer.offset_low
#print axioms BerryBuffer.integer_low
#print axioms BerryBuffer.count_example
