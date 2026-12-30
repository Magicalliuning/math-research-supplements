import Column

/-!
# What unbounded discrepancy would force inside a repeated patch
Liuning Peng (Magicalliuning), with OpenAI Codex (GPT-6).
-/
noncomputable section
namespace RotorBlock
open OMA.S_oeis_a402155 RotorCycles RotorTrace Finset

lemma singleton (a b h : ℕ) :
    flux {0} b h - flux {0} a h = shift a b h := by
  have x := conservation {0} a h
  have y := conservation {0} b h
  simp only [sum_singleton,mem_singleton,ite_true] at x y
  unfold shift
  omega

lemma sort_windows {F : Finset Point} {a b h : ℕ} (e : repeatFour F a b h) (ab : a ≤ b) :
    ∃ i j l, i+l ≤ j ∧ repeatFour F i j l ∧ shift i j l = shift a b h := by
  by_cases z : a+h ≤ b
  · exact ⟨a,b,h,z,e,rfl⟩
  refine ⟨a,a+h,b-a,by omega,?_,?_⟩
  · unfold repeatFour
    rw [show a+(b-a)=b by omega,show a+h+(b-a)=b+h by omega]
    exact ⟨e.2.1,e.1,e.2.2⟩
  · unfold shift count
    rw [show a+(b-a)=b by omega,show a+h+(b-a)=b+h by omega]
    ring

theorem disjoint_failure (bad : ¬ Four) (F : Finset Point) (B : ℕ) :
    ∃ i j l, i+l ≤ j ∧ repeatFour F i j l ∧ (B:ℤ) < |shift i j l| := by
  obtain ⟨a,b,h,e,s⟩ := (obstruction {0} (singleton_nonempty _)).mp bad F B
  rw [singleton] at s
  rcases le_total a b with l|l
  · obtain ⟨i,j,k,p,q,w⟩ := sort_windows e l
    exact ⟨i,j,k,p,q,w.symm ▸ s⟩
  · have e' : repeatFour F b a h :=
      ⟨e.1.symm,e.1.symm.trans e.2.2,e.1.symm.trans e.2.1⟩
    obtain ⟨i,j,k,p,q,w⟩ := sort_windows e' l
    refine ⟨i,j,k,p,q,?_⟩
    rw [w,shift,abs_sub_comm]
    exact s

/-- All four phase patterns agree, and the two blocks are disjoint. Each
direction carries a difference of ky units at every site of the triangle.
The offset 3 is south, 2 east, 1 north and 0 west. -/
def LargeTilts : Prop :=
  ∀ (F : Finset Point) (R B : ℕ),
    ∃ (a b h : ℕ) (k : ℤ), a+h ≤ b ∧ repeatFour (F ∪ box R) a b h ∧
      (B:ℤ) < |k| ∧
      ∀ (x : ℤ) (y : ℕ), 1 ≤ y → |x|+y ≤ (R:ℤ)+1 →
        turns4 a b h (x,y) = 4*k*y ∧
        ∀ d : ℤ, 0 ≤ d → d ≤ 3 → directed a b h (x,y) d = k*y

theorem exact_failure : ¬ Four ↔ LargeTilts := by
  constructor
  · intro bad F R B
    obtain ⟨G,sub,g⟩ := enlarge R (F ∪ box R)
    obtain ⟨a,b,h,le,e,u⟩ := disjoint_failure bad G B
    refine ⟨a,b,h,shift a b h,le,repeat_subset sub e,u,fun x y hy lim => ?_⟩
    exact ⟨tilt g (one_pattern e) y x lim,
      fun d _ _ => edge_tilt g (one_pattern e) y x d hy lim⟩
  · intro bad
    apply (obstruction {0} (singleton_nonempty _)).mpr
    intro F B
    obtain ⟨a,b,h,k,_,e,r,v⟩ := bad F 0 B
    have z := (v 0 1 le_rfl (by norm_num)).2 3 (by decide) le_rfl
    rw [Nat.cast_one,mul_one,bottom_difference] at z
    refine ⟨a,b,h,repeat_subset subset_union_left e,?_⟩
    rw [singleton,shift,z]
    exact r

theorem disjoint_test :
    Four ↔ ∃ (F : Finset Point) (B : ℕ),
      ∀ a b h, a+h ≤ b → repeatFour F a b h → |shift a b h| ≤ B := by
  constructor
  · intro g
    obtain ⟨F,b,h⟩ := (test {0} (singleton_nonempty _)).mp g
    exact ⟨F,b,fun i j k _ e => by rw [← singleton]; exact h i j k e⟩
  · rintro ⟨F,b,h⟩
    by_contra bad
    obtain ⟨i,j,k,l,r,e⟩ := disjoint_failure bad F b
    exact e.not_ge (h i j k l r)

end RotorBlock
end
#print axioms RotorBlock.disjoint_failure
#print axioms RotorBlock.exact_failure
#print axioms RotorBlock.disjoint_test
