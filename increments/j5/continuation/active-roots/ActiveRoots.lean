import OneRoot
import ListSlice

/-! Remove zero and duplicate candidate slots from the finite test.
Only negative first-column entries and their comparisons against
nonnegative entries need be indexed. -/
noncomputable section
open Set
namespace Qutrit.CommonList
open Qutrit.QuadraticProbe

def negSet (S : Finset (Fin 8)) (f : Fees) := S.filter (fun i => f i < 0)
def posSet (S : Finset (Fin 8)) (f : Fees) := S.filter (fun i => ¬ f i < 0)

def activeChoices (S : Finset (Fin 8)) (f : Fees) : Finset Choice :=
  let m := negSet S f
  let p := posSet S f
  let js := insert none (p.image some)
  insert none (insert (some none) ((m ×ˢ js).image (fun t => some (some t))))

theorem active_card (S : Finset (Fin 8)) (f : Fees) :
    (activeChoices S f).card ≤
      2 + (negSet S f).card * ((posSet S f).card + 1) := by
  let m := negSet S f
  let p := posSet S f
  let js : Finset (Option (Fin 8)) := insert none (p.image some)
  let ps : Finset Choice := (m ×ˢ js).image (fun t => some (some t))
  have hj : js.card ≤ p.card+1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _)
  have hp : ps.card ≤ m.card * (p.card+1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ hj
  have h₁ := Finset.card_insert_le (some none : Choice) ps
  have h₂ := Finset.card_insert_le (none : Choice) (insert (some none) ps)
  change (insert none (insert (some none) ps)).card ≤ 2 + m.card*(p.card+1)
  omega

theorem split_count (S : Finset (Fin 8)) (f : Fees) :
    (negSet S f).card + (posSet S f).card = S.card :=
  Finset.card_filter_add_card_filter_not _

theorem card_small (S : Finset (Fin 8)) (f : Fees) (n : ℕ) (hn : S.card ≤ n) :
    4 * (activeChoices S f).card ≤ 8 + (n+1)^2 := by
  have hs := split_count S f
  have hm := active_card S f
  let a := (negSet S f).card
  let b := (posSet S f).card+1
  have h : 4*(a*b) ≤ (a+b)^2 := by
    have hh : 4*((a:ℤ)*b) ≤ ((a:ℤ)+b)^2 := by
      linarith only [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast hh
  have h' := Nat.pow_le_pow_left (show a+b ≤ n+1 by unfold a b;omega) 2
  change (activeChoices S f).card ≤ 2+a*b at hm
  omega

theorem active_bound (S : Finset (Fin 8)) (f : Fees) :
    (activeChoices S f).card ≤ 22 ∧
    (S.card ≤ 5 → (activeChoices S f).card ≤ 11) ∧
    (S.card ≤ 3 → (activeChoices S f).card ≤ 6) := by
  have h8 : S.card ≤ 8 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
  refine ⟨?_,?_,?_⟩
  · have hh := card_small S f 8 h8;norm_num at hh;omega
  · intro h
    have hh := card_small S f 5 h;norm_num at hh;omega
  · intro h
    have hh := card_small S f 3 h;norm_num at hh;omega

theorem inactive_zero (S : Finset (Fin 8)) (b : Fees) (v w : ℝ) (j : Choice)
    (hj : j ∉ activeChoices S (marginAt 5 6 b (dir v w))) :
    tests (↑S) b v w j = ⟨0,0,0⟩ := by
  classical
  rcases j with _|(_|⟨i,(_|k)⟩)
  · exact False.elim (hj (Finset.mem_insert_self ..))
  · exact False.elim (hj (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
  · simp only [tests]
    split
    · next h =>
        exfalso; apply hj
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨(i,none),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr h,Finset.mem_insert_self ..⟩,rfl⟩
    · rfl
  · simp only [tests]
    split
    · next h =>
        exfalso; apply hj
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨(i,some k),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨h.1,h.2.2.1⟩,Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr
              ⟨h.2.1,not_lt.mpr h.2.2.2⟩,rfl⟩)⟩,rfl⟩
    · rfl

theorem zero_candidate {S : Finset (Fin 8)} {b : Fees} {v w : ℝ}
    (h : Section (↑S) b v w 0) : root (tests (↑S) b v w none) true = 0 := by
  have hw : w = 0 := le_antisymm (by linarith only [h.1.2.1.1]) h.1.1.1
  have hv : 0 ≤ v := h.1.1.1.trans h.1.1.2.1
  simp only [root,tests,hw,neg_zero,mul_zero,sub_zero]
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2*v)]
  norm_num

def ShortSlice (S : Finset (Fin 8)) (b : Fees) (v w : ℝ) : Prop :=
  ∃ j ∈ activeChoices S (marginAt 5 6 b (dir v w)),
    Section (↑S) b v w (root (tests (↑S) b v w j) true)

theorem shortened (S : Finset (Fin 8)) (b : Fees) (v w : ℝ) :
    Slice (↑S) b v w ↔ ShortSlice S b v w := by
  rw [slice_iff]
  have hzero (h : Section (↑S) b v w 0) : ShortSlice S b v w :=
    ⟨none,Finset.mem_insert_self ..,by rw [zero_candidate h];exact h⟩
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨h₁,h₂,h₃⟩ := (point_iff ..).mp h
    rcases (one_root_iff _).mp ⟨r,h₃⟩ with hz|⟨j,hj⟩
    · exact hzero ((point_iff ..).mpr ⟨h₁,h₂,hz⟩)
    have he := (point_iff ..).mpr ⟨h₁,h₂,hj⟩
    by_cases hp : j ∈ activeChoices S (marginAt 5 6 b (dir v w))
    · exact ⟨j,hp,he⟩
    rw [inactive_zero S b v w j hp] at he
    apply hzero
    simpa [root] using he
  · rintro ⟨j,_,h⟩;exact ⟨_,h⟩

theorem short_test (S : Finset (Fin 8)) (b : Fees) :
    ValidOn (↑S) b ↔ ∃ v w : ℝ, Sector v w ∧ w ≤ v^2 ∧ ShortSlice S b v w := by
  simp_rw [two_variable,shortened]

#print axioms active_bound
#print axioms inactive_zero
#print axioms zero_candidate
#print axioms shortened
#print axioms short_test
end Qutrit.CommonList
