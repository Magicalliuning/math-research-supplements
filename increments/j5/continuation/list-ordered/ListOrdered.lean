import ListDual

/-! Replace each of the two nonnegative triples by a decreasing one.
All eight prefix bounds improve together, for either middle order. -/
noncomputable section
open Matrix Set
open scoped BigOperators
namespace Qutrit.CommonList

def Nonneg (p : Triple) := ∀ i, 0 ≤ p i
def Ordered (p : Triple) := Nonneg p ∧ p 1 ≤ p 0 ∧ p 2 ≤ p 1

def Improves (p q : Triple) : Prop :=
  mass q = mass p ∧ ∀ i, charge 5 6 p i ≤ charge 5 6 q i ∧ charge 6 5 p i ≤ charge 6 5 q i

theorem Improves.trans {p q r : Triple} (a : Improves p q) (b : Improves q r) :
    Improves p r :=
  ⟨b.1.trans a.1,fun i => ⟨(a.2 i).1.trans (b.2 i).1,(a.2 i).2.trans (b.2 i).2⟩⟩

theorem Improves.refl (p : Triple) : Improves p p := ⟨rfl, fun _ => ⟨le_rfl,le_rfl⟩⟩

def swap01 (p : Triple) : Triple := ![p 1,p 0,p 2]
def swap12 (p : Triple) : Triple := ![p 0,p 2,p 1]

@[simp] theorem swap01_0 (p : Triple) : swap01 p 0 = p 1 := rfl
@[simp] theorem swap01_1 (p : Triple) : swap01 p 1 = p 0 := rfl
@[simp] theorem swap01_2 (p : Triple) : swap01 p 2 = p 2 := rfl
@[simp] theorem swap12_0 (p : Triple) : swap12 p 0 = p 0 := rfl
@[simp] theorem swap12_1 (p : Triple) : swap12 p 1 = p 2 := rfl
@[simp] theorem swap12_2 (p : Triple) : swap12 p 2 = p 1 := rfl

set_option maxHeartbeats 900000 in
theorem flip01 {p : Triple} (hn : Nonneg p) (h : p 0 ≤ p 1) : Improves p (swap01 p) := by
  have h1 := mul_le_mul_of_nonneg_right h (hn 2)
  have h2 := pow_le_pow_left₀ (hn 0) h 2
  refine ⟨by simp only [mass,swap01_0,swap01_1,swap01_2]; ring,?_⟩
  intro i
  fin_cases i <;> norm_num [charge,halfForm,step] <;>
    try constructor
  all_goals linarith only [h1,h2]

set_option maxHeartbeats 900000 in
theorem flip12 {p : Triple} (hn : Nonneg p) (h : p 1 ≤ p 2) : Improves p (swap12 p) := by
  have h1 := mul_le_mul_of_nonneg_left h (hn 0)
  have h2 := pow_le_pow_left₀ (hn 1) h 2
  refine ⟨by simp only [mass,swap12_0,swap12_1,swap12_2]; ring,?_⟩
  intro i
  fin_cases i <;> norm_num [charge,halfForm,step] <;>
    try constructor
  all_goals linarith only [h1,h2]

theorem sort01 {p : Triple} (h : Nonneg p) :
    ∃ q, Nonneg q ∧ q 1 ≤ q 0 ∧ q 1 = min (p 0) (p 1) ∧ q 2 = p 2 ∧ Improves p q := by
  rcases le_total (p 0) (p 1) with he|he
  · refine ⟨swap01 p,?_,he,(min_eq_left he).symm,rfl,flip01 h he⟩
    intro i
    fin_cases i <;> exact h _
  · exact ⟨p,h,he,(min_eq_right he).symm,rfl,.refl _⟩

theorem sorted_exists {p : Triple} (h : Nonneg p) :
    ∃ q, Ordered q ∧ Improves p q := by
  obtain ⟨q,hq,h10,_,_,hi⟩ := sort01 h
  rcases le_total (q 2) (q 1) with he|he
  · exact ⟨q,⟨hq,h10,he⟩,hi⟩
  have hw : Nonneg (swap12 q) := by
    intro i
    fin_cases i <;> exact hq _
  obtain ⟨r,hr,h10',hmin,h2,hj⟩ := sort01 hw
  refine ⟨r,⟨hr,h10',?_⟩,hi.trans ((flip12 hq he).trans hj)⟩
  rw [hmin,h2]
  exact le_min h10 he

def best (p : Triple) : Fees := fun i => max (charge 5 6 p i) (charge 6 5 p i)

theorem best_order (p : Triple) :
    best p = charge 5 6 p ∨ best p = charge 6 5 p := by
  have h (i : Fin 8) (hi : i ≠ 5) :
      best p i = charge 5 6 p i ∧ best p i = charge 6 5 p i := by
    simp [best,charge_agree p i hi]
  rcases le_total (charge 5 6 p 5) (charge 6 5 p 5) with ha|ha
  · right
    funext i
    by_cases he : i = 5
    · subst i; exact max_eq_right ha
    · exact (h i he).2
  · left
    funext i
    by_cases he : i = 5
    · subst i; exact max_eq_left ha
    · exact (h i he).1

theorem best_valid (p : Triple) {x : Spec} (hx : Feasible x) :
    bill (best p) x ≤ x 8 * mass p := by
  rcases best_order p with h|h
  · rw [h,← sub_nonneg,← halfForm_price]
    exact (halfForm_psd _ _ _).mp hx.2.2.1 p
  · rw [h,← sub_nonneg,← halfForm_price]
    exact (halfForm_psd _ _ _).mp hx.2.2.2 p

theorem ordered_dual (S : Mask) (b : Fees) :
    ValidOn S b ↔ ∃ p q : Triple, Ordered p ∧ Ordered q ∧ mass p + mass q = 1 ∧
      ∀ i ∈ S, b i ≤ charge 5 6 p i + charge 6 5 q i := by
  rw [exact_dual]
  constructor
  · intro h
    obtain ⟨x,hx,hn,hb⟩ := positive_pair h
    obtain ⟨p,hp,h₁⟩ := sorted_exists (p := x.1) (fun j => (hn j).1)
    obtain ⟨q,hq,h₂⟩ := sorted_exists (p := x.2) (fun j => (hn j).2)
    exact ⟨p,q,hp,hq,by rw [h₁.1,h₂.1]; exact hx,fun i hi =>
      (hb i hi).trans (add_le_add (h₁.2 i).1 (h₂.2 i).2)⟩
  · rintro ⟨p,q,_,_,hm,hb⟩
    exact ⟨(p,q),hm,hb⟩

/-- Either triple may now choose its own middle order once. -/
theorem ordered_best (S : Mask) (b : Fees) :
    ValidOn S b ↔ ∃ p q : Triple, Ordered p ∧ Ordered q ∧ mass p + mass q = 1 ∧
      ∀ i ∈ S, b i ≤ best p i + best q i := by
  constructor
  · intro h
    obtain ⟨p,q,hp,hq,hm,hb⟩ := (ordered_dual S b).mp h
    exact ⟨p,q,hp,hq,hm,fun i hi => (hb i hi).trans
      (add_le_add (le_max_left _ _) (le_max_right _ _))⟩
  · rintro ⟨p,q,_,_,hm,hb⟩ x hx hmask
    have he : bill (best p + best q) x = bill (best p) x + bill (best q) x := by
      simp only [bill, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hs : bill (best p + best q) x ≤ x 8 := by
      rw [he]
      have h := add_le_add (best_valid p hx) (best_valid q hx)
      rwa [← mul_add,hm,mul_one] at h
    refine le_trans (Finset.sum_le_sum ?_) hs
    intro i _
    by_cases hi : i ∈ S
    · exact mul_le_mul_of_nonneg_left (hb i hi) (sub_nonneg.mpr (hx.1 (Fin.castSucc_le_succ i)))
    · change gaps x i * _ ≤ gaps x i * _
      rw [hmask i hi, zero_mul, zero_mul]

#print axioms sorted_exists
#print axioms best_order
#print axioms ordered_dual
#print axioms ordered_best
end Qutrit.CommonList
