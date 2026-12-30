import FirstTools

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- A same-horizon form of the fractional boundary. No claim that the
-- additional boundary property is necessary for the original conjecture.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3 (H2 H3)
noncomputable section

def Rim : Prop :=
  ∀ (m : ℕ) (A B : Arm), B.a < A.a → A.a < B.a+1 → s A ≤ s B+1 →
    0 < G m (D A) B → G m A (W B) < 0 →
    p B*(-G m A (W B)) ≤ p A*(G m (W A) B-G m (D A) B)

lemma on_rim {m : ℕ} {A B : Arm} (pos : 0 < G m (D A) B) :
    G (m+1) A B =
      G m (D A) B + p A*(G m (W A) B-G m (D A) B) - p B*F m A (W B) := by
  rw [G_succ,posAvg,negAvg,J_eq _ pos.le,J_eq _ (pos.le.trans (G_order m A B)),
    F_eq _ (pos.le.trans (G_fail m A B))]
  ring

lemma clip_exact {m : ℕ} {A B : Arm} (pos : 0 < G m (D A) B) :
    J m (D A) B ≤ J (m+1) A B ↔
    p B*F m A (W B) ≤ p A*(G m (W A) B-G m (D A) B) := by
  rw [J_eq _ pos.le,J,on_rim pos]
  constructor
  · intro h
    rcases le_max_iff.mp h with h|h
    · linarith only [h]
    exact (pos.not_ge h).elim
  intro h
  exact le_trans (by linarith only [h]) (le_max_left _ _)

theorem rim_iff : Rim ↔ ∀ r : ℝ, 0 ≤ r → r < 1 → Edge r := by
  constructor
  · intro paid r _ small m A B pos eq ord
    rcases le_or_gt (G m (D A) B) 0 with weak|active
    · exact max_le (weak.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    apply (clip_exact active).mpr
    rcases le_or_gt 0 (G m A (W B)) with safe|loss
    · rw [F_eq _ safe,mul_zero]
      exact mul_nonneg (p_nonneg A) (sub_nonneg.mpr (G_order m A B))
    rw [F,max_eq_left (neg_nonneg.mpr loss.le)]
    exact paid m A B (by linarith only [pos,eq]) (by linarith only [eq,small]) ord active loss
  intro all m A B low high ord pos loss
  have h := (clip_exact pos).mp
    (all (A.a-B.a) (sub_nonneg.mpr low.le) (by linarith only [high]) m A B
      (sub_pos.mpr low) (by ring) ord)
  rwa [F,max_eq_left (neg_nonneg.mpr loss.le)] at h

theorem universal_shift (rim : Rim) (m : ℕ) (A B : Arm)
    (ord : s A ≤ s B) (inc : A.a ≤ B.a) :
    G m (D A) B ≤ G (m+1) A B := by
  let k := ⌈B.a-A.a⌉₊
  have lo : B.a-A.a ≤ k := Nat.le_ceil _
  have hi : (k:ℝ) < B.a-A.a+1 := Nat.ceil_lt_add_one (sub_nonneg.mpr inc)
  have r : 0 ≤ A.a+k-B.a := by linarith only [lo]
  have s : A.a+k-B.a < 1 := by linarith only [hi]
  exact strip_shift r s (rim_iff.mp rim _ r s) m A B ord inc k (by ring)

theorem rim_pays (rim : Rim) : H2 := by
  intro m x y u v _ hx hy hu hv wins losses _ _ _ active _
  let A : Arm := ⟨x,y,by linarith only [hx],hy⟩
  let B : Arm := ⟨u,v,hu,hv⟩
  have act : 0 < G m (D A) B := sub_pos.mpr active
  have ord : s A ≤ s B := by change x+y ≤ u+v;linarith only [wins,losses]
  have safe := paid_of_shift act (universal_shift rim m A B ord wins.le)
  rw [J_eq _ (act.le.trans (G_order _ _ _))] at safe
  have low : -G m A (W B) ≤ F m A (W B) := le_max_left _ _
  have h := (mul_le_mul_of_nonneg_left low (p_nonneg B)).trans ((F_cost m A B).trans safe)
  rw [G,neg_sub] at h
  exact h

theorem rim_and_late (rim : Rim) (late : H3) : BerryConnect.Full :=
  enough_after_contact (rim_pays rim) late

end
end BerryBuffer
#print axioms BerryBuffer.clip_exact
#print axioms BerryBuffer.rim_iff
#print axioms BerryBuffer.universal_shift
#print axioms BerryBuffer.rim_pays
#print axioms BerryBuffer.rim_and_late

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- Propagate a single linear inequality through all updates before the
-- positive comparison first leaves the ordered success counts.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3 (H2 H3)
noncomputable section

def StripTest : Prop :=
  ∀ (m : ℕ) (A B : Arm), 2 < A.a → B.a < A.a → A.a < B.a+1 → s A ≤ s B+1 →
    (m:ℝ)+s B+A.a < 3*A.b+3 →
    0 < G m (D A) B → G m A (W B) < 0 →
    p B*(-G m A (W B)) ≤ p A*(G m (W A) B-G m (D A) B)

lemma strip_clip (test : StripTest) (m : ℕ) (A B : Arm) (high : 2 < A.a)
    (low : B.a < A.a) (small : A.a < B.a+1) (ord : s A ≤ s B+1)
    (time : (m:ℝ)+s B+A.a < 3*A.b+3) :
    J m (D A) B ≤ J (m+1) A B := by
  rcases le_or_gt (G m (D A) B) 0 with weak|pos
  · exact max_le (weak.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
  apply (clip_exact pos).mpr
  rcases le_or_gt 0 (G m A (W B)) with safe|loss
  · rw [F_eq _ safe,mul_zero]
    exact mul_nonneg (p_nonneg A) (sub_nonneg.mpr (G_order m A B))
  rw [F,max_eq_left (neg_nonneg.mpr loss.le)]
  exact test m A B high low small ord time pos loss

lemma clipped_child {m : ℕ} {A B : Arm} (inc : A.a ≤ B.a)
    (ih : s A ≤ s B → G m (D A) B ≤ G (m+1) A B) :
    J m (D A) B ≤ J (m+1) A B := by
  rcases le_total (s A) (s B) with h|h
  · exact max_le_max_right _ (ih h)
  have b : B.b ≤ A.b+1 := by unfold s at h;linarith only [h,inc]
  exact max_le ((G_bad m (A:=D A) (B:=B) inc b).trans (J_nonneg _ _ _)) (J_nonneg _ _ _)

theorem shift_under (test : StripTest) (m : ℕ) (A B : Arm)
    (big : 1 < A.a) (inc : A.a ≤ B.a) (ord : s A ≤ s B)
    (time : (m:ℝ)+s B+A.a < 3*A.b+3) :
    G m (D A) B ≤ G (m+1) A B := by
  induction m generalizing A B with
  | zero => exact first_shift _ _ ord
  | succ m ih =>
    rw [Nat.cast_succ] at time
    refine advance ?_ ?_ ?_ ?_
    · rcases le_or_gt (W A).a B.a with l|g
      · refine clipped_child l (fun z => ih (W A) B
          (show 1 < A.a+1 by linarith only [big]) l z ?_)
        change (m:ℝ)+s B+(A.a+1) < 3*A.b+3
        linarith only [time]
      rcases inc.eq_or_lt with same|less
      · have b : A.b ≤ B.b := by unfold s at ord;linarith only [same,ord]
        exact (one_ahead m (A:=W A) (B:=B)
          (show B.a+1 ≤ A.a+1 by linarith only [same]) b).trans (le_max_left _ _)
      exact strip_clip test m (W A) B (show 2 < A.a+1 by linarith only [big])
        g (show A.a+1 < B.a+1 by linarith only [less]) (by rw [sW];linarith only [ord])
        (show (m:ℝ)+s B+(A.a+1)<3*A.b+3 by linarith only [time])
    · exact clipped_child inc (fun z => ih (D A) B big inc z
        (show (m:ℝ)+s B+A.a < 3*(A.b+1)+3 by linarith only [time]))
    · exact ih A (W B) big (inc.trans (le_add_of_nonneg_right zero_le_one))
        (by rw [sW];linarith only [ord]) (by rw [sW];linarith only [time])
    exact ih A (D B) big inc (by rw [sD];linarith only [ord]) (by rw [sD];linarith only [time])

lemma time_in_strip {m : ℕ} {A B : Arm} (big : 1 < A.a)
    (inc : A.a < B.a) (loss : A.b+1 < B.b)
    (mean : p A ≤ p B) (time : p A*((m:ℝ)+1+(s B-s A)) ≤ 2)
    (pos : 0 < G m (D A) B) :
    (m:ℝ)+s B+A.a < 3*A.b+3 := by
  have two : 2 ≤ m := by
    by_contra! low
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
    · rw [G_zero] at pos
      linarith only [pos,pD_lt A,mean]
    exact pos.not_ge (OMA.R_finance_berry_two_armed_bandit_R3.lost_one A.a A.b B.a B.b
      A.ha A.hb B.ha B.hb mean)
  have t : (2:ℝ) ≤ m := by exact_mod_cast two
  have h : 4 < (m:ℝ)+1+(s B-s A) := by unfold s;linarith only [t,inc,loss]
  have prod := mul_pos (sub_pos.mpr big) (sub_pos.mpr h)
  have budget : A.a*((m:ℝ)+1+(s B-s A)) ≤ 2*s A := by
    have r := mul_le_mul_of_nonneg_right time (s_pos A).le
    rw [mul_right_comm,ps] at r
    exact r
  unfold s at prod budget ⊢
  linarith only [prod,budget]

theorem strip_pays (test : StripTest) : H2 := by
  intro m x y u v _ hx hy hu hv wins losses mean bound _ active _
  let A : Arm := ⟨x,y,by linarith only [hx],hy⟩
  let B : Arm := ⟨u,v,hu,hv⟩
  have act : 0 < G m (D A) B := sub_pos.mpr active
  have ord : s A ≤ s B := by change x+y ≤ u+v;linarith only [wins,losses]
  have time := time_in_strip (m:=m) (A:=A) (B:=B) hx wins losses mean bound act
  have safe := paid_of_shift act (shift_under test m A B hx wins.le ord time)
  rw [J_eq _ (act.le.trans (G_order _ _ _))] at safe
  have low : -G m A (W B) ≤ F m A (W B) := le_max_left _ _
  have h := (mul_le_mul_of_nonneg_left low (p_nonneg B)).trans ((F_cost m A B).trans safe)
  rw [G,neg_sub] at h
  exact h

theorem strip_and_late (test : StripTest) (late : H3) : BerryConnect.Full :=
  enough_after_contact (strip_pays test) late

end
end BerryBuffer
#print axioms BerryBuffer.shift_under
#print axioms BerryBuffer.time_in_strip
#print axioms BerryBuffer.strip_pays
#print axioms BerryBuffer.strip_and_late
