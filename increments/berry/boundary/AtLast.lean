import OnePath

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Coupled histories with one success on the observed side. The unobserved
-- side may already have failures. All indices count remaining decisions
-- after the first pull in the relevant comparison.
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le finite_range)
noncomputable section

structure Row (h i j : ℕ) (r : ℝ) (X Y A B C : Arm) : Prop where
  initial : Assignment X Y r
  a : A.a=Y.a
  b : B.a=X.a+1
  c : C.a=Y.a+1
  left : s B=s X+i
  right : s C=s Y+i
  fresh : s A=s Y+j
  earlier : j ≤ i
  order : A.a ≤ B.a
  separate : A.b+1 < B.b
  above : r*i ≤ 1
  length : r*((h:ℝ)+1+i+j) ≤ 2

variable {h i j : ℕ} {X Y A B C : Arm} {r : ℝ}

lemma Row.leftlead (e : Row h i j r X Y A B C) : lead r B = 1-r*i := by
  rw [lead,e.b,e.left]
  have a : r*s X=X.a := by rw [← e.initial.small,ps]
  linarith only [a]

lemma Row.rightlead (e : Row h i j r X Y A B C) : lead r C = 1-r*i := by
  rw [lead,e.c,e.right]
  have a : r*s Y=Y.a := by rw [← e.initial.large,ps]
  linarith only [a]

lemma Row.baselead (e : Row h i j r X Y A B C) : lead r A = -(r*j) := by
  rw [lead,e.a,e.fresh]
  have a : r*s Y=Y.a := by rw [← e.initial.large,ps]
  linarith only [a]

lemma Row.mass (e : Row h i j r X Y A B C) : s A+1 < s B := by
  unfold s
  linarith only [e.order,e.separate]

lemma Row.mass_order (e : Row h i j r X Y A B C) : s B ≤ s C := by
  rw [e.left,e.right]
  exact add_le_add e.initial.order le_rfl

lemma Row.mean (e : Row h i j r X Y A B C) : p C ≤ p B :=
  mean_order e.mass_order (e.rightlead.trans e.leftlead.symm)
    (by rw [e.rightlead];exact sub_nonneg.mpr e.above)

lemma Row.nextA (e : Row (h+1) i j r X Y A B C) (sep : A.b+1+1 < B.b) :
    Row h i (j+1) r X Y (D A) B C := by
  have ij : j+1 ≤ i := by
    have u : (j:ℝ)+1 ≤ i := by
      linarith only [e.fresh,e.mass,e.mass_order,e.right]
    exact_mod_cast u
  have t := e.length
  rw [Nat.cast_succ] at t
  refine ⟨e.initial,e.a,e.b,e.c,e.left,e.right,?_,ij,e.order,sep,e.above,?_⟩
  · rw [sD,e.fresh,Nat.cast_succ,add_assoc]
  rw [Nat.cast_succ]
  linarith only [t]

lemma Row.nextB (e : Row (h+1) i j r X Y A B C) (stay : r*((i+1:ℕ):ℝ) ≤ 1) :
    Row h (i+1) j r X Y A (D B) (D C) := by
  have t := e.length
  rw [Nat.cast_succ] at t
  refine ⟨e.initial,e.a,e.b,e.c,?_,?_,e.fresh,e.earlier.trans (Nat.le_succ _),e.order,
    (show A.b+1<B.b+1 by linarith only [e.separate]),stay,?_⟩
  · rw [sD,e.left,Nat.cast_succ,add_assoc]
  · rw [sD,e.right,Nat.cast_succ,add_assoc]
  rw [Nat.cast_succ]
  linarith only [t]

lemma Row.firstWin (e : Row (h+1) i j r X Y A B C) :
    J h (W (D A)) B ≤ J (h+1) (W A) C := by
  have len := e.length
  rw [Nat.cast_succ] at len
  have space : Room h r C (W (D A)) := by
    refine ⟨e.initial.pos.le,e.initial.lt.le,?_,?_,?_⟩
    · rw [e.rightlead];exact sub_nonneg.mpr e.above
    · rw [sW,sD,e.fresh,e.right,e.rightlead]
      linarith only [len]
    rw [e.rightlead,win,lose,e.baselead]
    linarith only [len]
  have t := compare (A:=B) space e.mass_order (e.rightlead.trans e.leftlead.symm)
  rw [G_swap h C (W (D A)),G_swap h B (W (D A))] at t
  have m : s (W A) ≤ s C := by rw [sW];exact e.mass.le.trans e.mass_order
  have same : (W A).a+(0:ℕ)=C.a := by
    change A.a+1+(0:ℕ)=_
    rw [Nat.cast_zero,add_zero,e.a,e.c]
  exact max_le_max_right _ ((neg_le_neg_iff.mp t).trans (integer_shift h (W A) C m 0 same))

lemma Row.otherWin (e : Row (h+1) i j r X Y A B C) :
    F (h+1) A (W C) ≤ F h (D A) (W B) := by
  have len := e.length
  rw [Nat.cast_succ] at len
  have space : Room h r (W C) (D A) := by
    refine ⟨e.initial.pos.le,e.initial.lt.le,?_,?_,?_⟩
    · rw [win,e.rightlead];linarith only [e.initial.lt,e.above]
    · rw [sD,sW,e.fresh,e.right,win,e.rightlead]
      linarith only [len]
    rw [win,e.rightlead,lose,e.baselead]
    linarith only [len]
  have u := compare (A:=W B) space (by rw [sW,sW];linarith only [e.mass_order])
    (by rw [win,win,e.rightlead,e.leftlead])
  rw [G_swap h (W C) (D A),G_swap h (W B) (D A)] at u
  have m : s A ≤ s (W C) := by rw [sW];linarith only [e.mass,e.mass_order]
  have inc : A.a+(2:ℕ)=(W C).a := by
    change A.a+(2:ℕ)=C.a+1
    push_cast
    linarith only [e.a,e.c]
  exact max_le_max_right _ (neg_le_neg ((neg_le_neg_iff.mp u).trans
    (integer_shift h A (W C) m 2 inc)))

end
end BerryBuffer
#print axioms BerryBuffer.Row.firstWin
#print axioms BerryBuffer.Row.otherWin

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The failure line has a single final index i=floor(1/r).
namespace BerryBuffer
open BerryLow
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le finite_range)
noncomputable section

variable {h i j : ℕ} {X Y A B C : Arm} {r : ℝ}

def LastTest : Prop :=
  ∀ (r : ℝ) (X Y A B C : Arm) (h i j : ℕ), Row (h+1) i j r X Y A B C →
    i = ⌊1/r⌋₊ → 1 ≤ j → h+1+j ≤ i →
    J (h+1) (D C) A ≤ J h (D B) (D A)

lemma end_index (e : Row (h+1) i j r X Y A B C) (drop : 1 < r*((i+1:ℕ):ℝ)) :
    i=⌊1/r⌋₊ ∧ h+1+j ≤ i := by
  have q := e.initial.pos
  have a : (i:ℝ) ≤ 1/r := (le_div_iff₀ q).mpr (by rw [mul_comm];exact e.above)
  have b : 1/r < ((i+1:ℕ):ℝ) := (div_lt_iff₀ q).mpr (by rwa [mul_comm])
  have ib : ⌊1/r⌋₊ < i+1 := (Nat.floor_lt (by positivity : 0 ≤ 1/r)).mpr b
  have ia := Nat.le_floor a
  have t := e.length
  rw [Nat.cast_succ] at t drop
  have low : (h:ℝ)+j < i := by
    apply lt_of_mul_lt_mul_left _ q.le
    linarith only [drop,t]
  have v : h+j < i := by exact_mod_cast low
  exact ⟨by omega,by omega⟩

lemma last_step (test : LastTest) (e : Row (h+1) i j r X Y A B C)
    (drop : 1 < r*((i+1:ℕ):ℝ)) :
    F (h+1) A (D C) ≤ F h (D A) (D B) := by
  rw [F_swap,F_swap]
  obtain ⟨eq,t⟩ := end_index e drop
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · have ae : p A=r := by
      rw [p,e.fresh,e.a,Nat.cast_zero,add_zero]
      exact e.initial.large
    have low : p (D C) ≤ r := by
      rw [pD,div_le_iff₀ (add_pos (s_pos C) one_pos),e.c,e.right]
      rw [Nat.cast_succ] at drop
      have y : r*s Y=Y.a := by rw [← e.initial.large,ps]
      linarith only [drop,y]
    have ord : s A ≤ s (D C) := by rw [sD];linarith only [e.mass,e.mass_order]
    have lim : s A+((h+1:ℕ):ℝ) ≤ s (D C)+4 := by
      have u : (h:ℝ)+1 ≤ i := by exact_mod_cast (show h+1 ≤ i by omega)
      rw [sD,e.fresh,e.right,Nat.cast_zero,Nat.cast_succ]
      linarith only [u]
    have z : 0 ≤ G (h+1) A (D C) := sub_nonneg.mpr
      (finite_range _ _ _ _ _ A.ha A.hb (D C).ha (D C).hb ord (low.trans_eq ae.symm) lim)
    rw [← F_swap,F_eq _ z]
    exact J_nonneg _ _ _
  exact test r X Y A B C h i j e eq pos t

theorem coupled (test : LastTest) (e : Row h i j r X Y A B C) :
    G h (D A) B ≤ G (h+1) A C := by
  induction h generalizing i j A B C with
  | zero =>
    apply le_trans _ (first_shift A C (by linarith only [e.mass,e.mass_order]))
    rw [G_zero,G_zero]
    exact sub_le_sub le_rfl e.mean
  | succ h ih =>
    have good : J h (D (D A)) B ≤ J (h+1) (D A) C := by
      rcases lt_or_ge (A.b+1+1) B.b with sep|close
      · exact max_le_max_right _ (ih (e.nextA sep))
      have gone := G_bad h (A:=D (D A)) (B:=B) e.order close
      exact max_le (gone.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
    have west : F (h+1) A (D C) ≤ F h (D A) (D B) := by
      rcases le_or_gt (r*((i+1:ℕ):ℝ)) 1 with stay|drop
      · exact max_le_max_right _ (neg_le_neg (ih (e.nextB stay)))
      exact last_step test e drop
    have rival : F h (D A) (D B) ≤ F h (D A) (W B) := by
      rw [F_swap,F_swap];exact J_order _ _ _
    rw [G_succ h,G_succ (h+1)]
    exact sub_le_sub
      (avg_le (p_nonneg _) (p_lt _).le (pD_lt A).le e.firstWin good (J_order _ _ _))
      (avg_le (p_nonneg _) (p_lt _).le e.mean e.otherWin west rival)

end
end BerryBuffer
#print axioms BerryBuffer.end_index
#print axioms BerryBuffer.last_step
#print axioms BerryBuffer.coupled
