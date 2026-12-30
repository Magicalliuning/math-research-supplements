import MonoDrift
/-!
# Four equal endpoint patterns suffice for A402155
Liuning Peng (Magicalliuning) with OpenAI Codex (GPT-6).
-/
noncomputable section
namespace RotorBlock
open OMA.S_oeis_a402155 RotorCycles RotorOdometer Finset

def word (F : Finset Point) (n : ℕ) : F → Fin 4 :=
  fun p => ⟨(st (stopTime n)).rot p.val,rot_lt_four _ _⟩

def repeatFour (F : Finset Point) (a b h : ℕ) : Prop :=
  word F a = word F b ∧ word F a = word F (a+h) ∧ word F a = word F (b+h)

lemma one_pattern {F : Finset Point} {a b h : ℕ} (e : repeatFour F a b h) :
    both F a b h := by
  constructor
  · intro v hv
    exact congrArg Fin.val (congrFun e.1 ⟨v,hv⟩)
  · intro v hv
    exact congrArg Fin.val (congrFun (e.2.1.symm.trans e.2.2) ⟨v,hv⟩)

lemma repeat_subset {F G : Finset Point} (sub : F ⊆ G)
    {a b h : ℕ} (e : repeatFour G a b h) : repeatFour F a b h := by
  have pass (i j : ℕ) (t : word G i=word G j) : word F i = word F j := by
    funext v
    exact congrFun t ⟨v.val,sub v.property⟩
  exact ⟨pass _ _ e.1,pass _ _ e.2.1,pass _ _ e.2.2⟩

theorem score_test (F : Finset Point) :
    Four ↔ ∃ B : ℕ, ∀ a b h, repeatFour F a b h →
       |(score (a+h)-score a) - (score (b+h)-score b)| ≤ B := by
  have convert : Four ↔ MonoBlocks.Bounded score := by
    rw [RotorScoreReduction.exact_score_iff]
    constructor
    · rintro ⟨b,h⟩
      exact ⟨b.toNat,fun i => (h i).trans (by omega)⟩
    · rintro ⟨b,h⟩; exact ⟨b,h⟩
  classical
  rw [convert,MonoBlocks.color_test score (word F) slow drift]
  constructor
  · rintro ⟨B,h⟩
    refine ⟨B,fun a b l e => ?_⟩
    exact h _ _ _ _ _ rfl e.2.1.symm e.1.symm e.2.2.symm (by omega)
  · rintro ⟨B,h⟩
    refine ⟨B,fun v i j k l ei ej ek el eq => ?_⟩
    rcases le_total i j with le|le
    · have same : repeatFour F i k (j-i) := by
        unfold repeatFour
        rw [show i+(j-i)=j by omega,show k+(j-i)=l by omega,ei,ej,ek,el]
        exact ⟨rfl,rfl,rfl⟩
      have t := h i k _ same
      rw [show i+(j-i)=j by omega,show k+(j-i)=l by omega] at t
      exact t
    · have same : repeatFour F j l (i-j) := by
        unfold repeatFour
        rw [show j+(i-j)=i by omega,show l+(i-j)=k by omega,ei,ej,ek,el]
        exact ⟨rfl,rfl,rfl⟩
      have t := h j l _ same
      rw [show j+(i-j)=i by omega,show l+(i-j)=k by omega] at t
      rw [abs_le] at t ⊢
      omega

def returnBound (A : Finset ℤ) : Prop :=
  ∃ (F : Finset Point) (B : ℕ), ∀ a b h, repeatFour F a b h →
    |flux A b h - flux A a h| ≤ B

theorem test (A : Finset ℤ) (ha : A.Nonempty) :
    Four ↔ returnBound A := by
  constructor
  · intro g
    obtain ⟨F,B,h⟩ := (criterion A ha).mp g
    exact ⟨F,B,fun _ _ _ e => h _ _ _ (one_pattern e)⟩
  · rintro ⟨F,B,hF⟩
    obtain ⟨G,hG⟩ := finite_translation A
    obtain ⟨H,hH⟩ := one_target 1
    let K := F ∪ G ∪ H
    apply (score_test K).mpr
    refine ⟨4*B,fun i j l ht => ?_⟩
    have e := hF i j l (repeat_subset (show F ⊆ K by unfold K;intro v hv;simp [hv]) ht)
    have m := one_pattern ht
    have g := both_of_subset (show G ⊆ K by unfold K;intro v hv;simp [hv]) m
    have v := hH i j l (both_of_subset (show H ⊆ K by unfold K;intro v hv;simp [hv]) m)
    rw [flux_translation hG g,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (A.card:ℤ))] at e
    have p : (1:ℤ) ≤ A.card := by exact_mod_cast card_pos.mpr ha
    have b := (le_mul_of_one_le_left (abs_nonneg _) p).trans e
    rw [score_block,score_block,abs_le]
    rw [abs_le] at b
    omega

theorem obstruction (A : Finset ℤ) (ha : A.Nonempty) :
    ¬Four ↔ ∀ (F : Finset Point) (B : ℕ), ∃ a b h, repeatFour F a b h ∧
      (B:ℤ) < |flux A b h - flux A a h| := by
  rw [test A ha,returnBound]
  push Not
  rfl

end RotorBlock
end
#print axioms RotorBlock.score_test
#print axioms RotorBlock.test
#print axioms RotorBlock.obstruction
