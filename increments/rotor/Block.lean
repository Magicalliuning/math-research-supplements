import Returns

/-!
# Recovering a finite landing profile up to one integer
Liuning Peng (Magicalliuning), assisted by OpenAI Codex (GPT-6).
This proof treats the beginning and end phases separately.
-/
noncomputable section
namespace RotorBlock
open RotorCycles RotorTrace RotorSpectrum RotorOdometer RotorDepartures
open OMA.S_oeis_a402155 Finset

abbrev Point := ℤ × ℤ

def count (a h : ℕ) (j : ℤ) : ℤ := (c (a+h) j:ℤ) - c a j

def same (F : Finset Point) (a b : ℕ) : Prop :=
  ∀ v ∈ F, (st (stopTime a)).rot v = (st (stopTime b)).rot v

def both (F : Finset Point) (a b h : ℕ) := same F a b ∧ same F (a+h) (b+h)

lemma same_of_subset {F G : Finset Point} (sub : F ⊆ G) {a b : ℕ} (h : same G a b) :
    same F a b := fun v hv => h v (sub hv)

lemma both_of_subset {F G : Finset Point} (sub : F ⊆ G) {a b h : ℕ} (t : both G a b h) :
    both F a b h := ⟨same_of_subset sub t.1, same_of_subset sub t.2⟩

lemma real_match {F : Finset Point} {a b : ℕ} (h : same F a b) :
    Match F (realTable a) (realTable b) := by
  intro v hv
  by_cases p : 1 ≤ v.2
  · have e := h v hv
    rw [phase_eq _ _ (by omega),phase_eq _ _ (by omega)] at e
    simp only [realTable,asInt,row,if_pos p]
    omega
  · simp [realTable,asInt,row,p]

lemma one_target (i : ℤ) :
    ∃ F : Finset Point, ∀ a b h, both F a b h →
      count a h i - count b h i = count a h 0 - count b h 0 := by
  obtain ⟨F,hF⟩ := read_diff i (1/2) (by norm_num)
  refine ⟨F,fun a b h hab => ?_⟩
  have L : |diff a i - diff b i| < 1/2 := hF a b _ _ (actual _) (actual _) (real_match hab.1)
  have R : |diff (a+h) i - diff (b+h) i| < 1/2 :=
    hF _ _ _ _ (actual _) (actual _) (real_match hab.2)
  have v : |((count a h i - count b h i - (count a h 0 - count b h 0):ℤ):ℝ)| < 1 := by
    rw [abs_lt] at *
    unfold count
    unfold diff at L R
    push_cast at L R ⊢
    constructor <;> linarith
  have w : |count a h i - count b h i - (count a h 0 - count b h 0)| < (1:ℤ) := by
    exact_mod_cast v
  rw [abs_lt] at w
  omega

def translates (A : Finset ℤ) (F : Finset Point) : Prop :=
  ∀ a b h : ℕ, both F a b h → ∀ i ∈ A,
    count a h i - count b h i = count a h 0 - count b h 0

theorem finite_translation (A : Finset ℤ) : ∃ F, translates A F := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,fun _ _ _ _ _ e => (notMem_empty _ e).elim⟩
  | @insert j A _ ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨G,hG⟩ := one_target j
    refine ⟨F ∪ G,fun a b h ht i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hA
    · exact hG _ _ _ (both_of_subset subset_union_right ht)
    · exact hF _ _ _ (both_of_subset subset_union_left ht) i hA

def north (n : ℕ) (x : ℤ) : ℤ :=
  (RotorStacks.sent (stopTime n) (x,1) 2:ℤ)-RotorStacks.sent (stopTime n) (x,2) 0

def east (n : ℕ) (x : ℤ) : ℤ :=
  (RotorStacks.sent (stopTime n) (x,1) 1:ℤ)-RotorStacks.sent (stopTime n) (x+1,1) 3

def net (n : ℕ) (x : ℤ) := east n x - east n (x-1) + north n x

/-- The net outward current through nonabsorbing edges at the first-row sites A.
Sums cancel both copies of every internal horizontal edge. -/
def flux (A : Finset ℤ) (a h : ℕ) :=
  ∑ x ∈ A, (net (a+h) x - net a x)

open RotorStacks in
theorem local_flow (n : ℕ) (x : ℤ) :
    net n x + c n x = if x = 0 then (n:ℤ) else 0 := by
  have h := completed n x 1 le_rfl
  have g := count_eq n x
  simp only [odometer,incoming,sent,exits,Prod.mk.injEq,and_true,
    bottomDepartures,show (1:ℤ)+1 = 2 by decide,sub_self,ite_true,ite_false,
    Int.one_ne_zero] at h g
  simp only [net,east,north,sent,exits,sub_add_cancel,Int.one_ne_zero,ite_false]
  by_cases e : x=0
  · rw [if_pos e]; rw [if_pos e.symm] at h;omega
  · rw [if_neg e]; rw [if_neg (Ne.symm e)] at h;omega

theorem conservation (A : Finset ℤ) (a h : ℕ) :
    flux A a h + (∑ x ∈ A, count a h x) = if 0 ∈ A then (h:ℤ) else 0 := by
  rw [flux,← sum_add_distrib]
  have step (x : ℤ) :
      net (a+h) x - net a x + count a h x = if x=0 then (h:ℤ) else 0 := by
    have e := local_flow (a+h) x
    have f := local_flow a x
    unfold count
    split_ifs at * <;> omega
  simp only [step,sum_ite_eq']

theorem flux_translation {A : Finset ℤ} {F : Finset Point} (hf : translates A F)
    {a b h : ℕ} (equiv : both F a b h) :
    flux A b h - flux A a h = A.card * (count a h 0 - count b h 0) := by
  have eq : (∑ i ∈ A, count a h i) - (∑ i ∈ A, count b h i) =
      A.card * (count a h 0 - count b h 0) := by
    rw [← sum_sub_distrib]
    calc
      _ = ∑ _i ∈ A, (count a h 0 - count b h 0) :=
        sum_congr rfl (hf a b h equiv)
      _ = _ := by simp [mul_sub]
  linarith [conservation A a h,conservation A b h]

theorem recover (A : Finset ℤ) (ha : A.Nonempty) :
    ∃ F : Finset Point, ∀ a b h : ℕ, both F a b h →
      (A.card:ℤ) ∣ flux A b h - flux A a h ∧
      (flux A b h = flux A a h ↔ ∀ i ∈ A, count a h i = count b h i) := by
  obtain ⟨F,hF⟩ := finite_translation A
  refine ⟨F,fun a b h ht => ?_⟩
  have e := flux_translation hF ht
  have p : (A.card:ℤ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ha).ne'
  refine ⟨⟨_,e⟩,?_⟩
  constructor
  · intro hg i hi
    have z := (mul_eq_zero.mp (e.symm.trans (sub_eq_zero.mpr hg))).resolve_left p
    exact sub_eq_zero.mp ((hF _ _ _ ht i hi).trans z)
  · intro g
    obtain ⟨i,hi⟩ := ha
    have z : count a h 0 - count b h 0 = 0 := (hF _ _ _ ht i hi).symm.trans (sub_eq_zero.mpr (g i hi))
    rw [z,mul_zero] at e
    exact sub_eq_zero.mp e

end RotorBlock
end
#print axioms RotorBlock.finite_translation
#print axioms RotorBlock.recover
