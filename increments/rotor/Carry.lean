import Readout

/-!
# Adding two finite A402155 balance solutions

Liuning Peng (Magicalliuning), assisted by OpenAI Codex, GPT-6.
Extends the signed cut in Readout.lean and uses its source credits.
-/

noncomputable section
namespace RotorCycles
open Finset OMA.S_oeis_a402155

/-- Circular distance of a stack from its initial phase. -/
def depth (z : ℤ) := min (z%4) (4-z%4)

def overlap (z w : ZTable) (v : ℤ × ℤ) := min (depth (z v)) (depth (w v))

lemma depth_nonneg (x : ℤ) : 0 ≤ depth x := by unfold depth; omega
lemma depth_cap (x : ℤ) : depth x ≤ 2 := by unfold depth; omega
lemma overlap_nonneg (z w : ZTable) (v : ℤ × ℤ) : 0 ≤ overlap z w v :=
  le_min (depth_nonneg _) (depth_nonneg _)

/-- One direction's rounding defect on superposition. -/
def carry (a b d : ℤ) : ℤ := (a+d)/4+(b+d)/4-(a+b+d)/4
def side (e : Bool) (a b : ℤ) := if e then pos a b else pos b a
def bump (e : Bool) (a b d : ℤ) := side e (carry a b d) 0

lemma side_sub (e : Bool) (a b t : ℤ) : side e a b ≤ side e a t + side e t b := by
  cases e <;> simp only [side,if_true,Bool.false_eq_true,if_false,pos] <;> omega

lemma side_add (e : Bool) (a b x y : ℤ) :
    side e (a+b) (x+y) ≤ side e a x + side e b y := by
  cases e
  · exact pos_add x y a b
  · exact pos_add a b x y

lemma side_zero (e : Bool) (a b : ℤ) : side e a b = side e (a-b) 0 := by
  cases e <;> simp [side,pos]

lemma side_nonneg (e : Bool) (a b : ℤ) : 0 ≤ side e a b := by
  cases e <;> exact le_max_right _ _

lemma carry_reduce (a b d : ℤ) : carry a b d = carry (a%4) (b%4) d := by
  unfold carry
  have h1 : (a+d)/4 = a/4+(a%4+d)/4 := by omega
  have h2 : (b+d)/4 = b/4+(b%4+d)/4 := by omega
  have h3 : (a+b+d)/4 = a/4+b/4+(a%4+b%4+d)/4 := by omega
  omega

private theorem small_table :
    ∀ (e : Bool) (i j : Fin 4),
    let a := (i.val:ℤ)
    let b := (j.val:ℤ)
    bump e a b 3 + bump e a b 2 + bump e a b 1 + bump e a b 0 =
      min (depth a) (depth b) := by
  decide +kernel

/-- Equality, separately for positive and negative parts, for arbitrary signed quotas. -/
theorem carry_mass (e : Bool) (a b : ℤ) :
    bump e a b 3 + bump e a b 2 + bump e a b 1 + bump e a b 0 =
      min (depth a) (depth b) := by
  let i : Fin 4 := ⟨(a%4).toNat,by omega⟩
  let j : Fin 4 := ⟨(b%4).toNat,by omega⟩
  have h := small_table e i j
  have hi : (i.val:ℤ)=a%4 := by dsimp [i]; omega
  have hj : (j.val:ℤ)=b%4 := by dsimp [j]; omega
  simp only [hi,hj,depth,Int.emod_emod] at h
  unfold bump depth
  rw [carry_reduce a b 3,carry_reduce a b 2,carry_reduce a b 1,carry_reduce a b 0]
  exact h

lemma bump_sum (z w : ZTable) (e : Bool) (d : ℤ) (hd : 0 ≤ d ∧ d < 4) (S : Finset (ℤ × ℤ))
    (hh : ∀ v, z v % 4 ≠ 0 → w v % 4 ≠ 0 → v ∈ S)
    (D : Finset (ℤ × ℤ)) (offset : ℤ × ℤ) :
    (∑ v ∈ D, bump e (z (v+offset)) (w (v+offset)) d) ≤
    ∑ v ∈ S, bump e (z v) (w v) d := by
  let f (v : ℤ × ℤ) := bump e (z v) (w v) d
  let Y := D.image (fun v => v+offset)
  have inj : Set.InjOn (fun v => v+offset) (D: Set (ℤ × ℤ)) :=
    fun _ _ _ _ h => add_right_cancel h
  have inc : ∑ v ∈ Y, f v ≤ ∑ v ∈ S ∪ Y, f v :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => side_nonneg _ _ _)
  have eq : ∑ v ∈ S, f v = ∑ v ∈ S ∪ Y, f v := by
    apply sum_subset subset_union_left
    intro v _ hv
    have r : z v % 4 = 0 ∨ w v % 4 = 0 := by
      by_contra! h
      exact hv (hh v h.1 h.2)
    have zero : carry (z v) (w v) d = 0 := by
      rcases r with r|r <;> unfold carry <;> omega
    simp [f,bump,zero,side,pos]
  rw [← eq] at inc
  unfold Y at inc
  rw [sum_image inj] at inc
  exact inc

theorem carry_bound (z w : ZTable) (e : Bool) (S : Finset (ℤ × ℤ))
    (hh : ∀ v, z v % 4 ≠ 0 → w v % 4 ≠ 0 → v ∈ S)
    (D : Finset (ℤ × ℤ)) :
    (∑ v ∈ D, side e (ZA z v.1 v.2 + ZA w v.1 v.2) (ZA (z+w) v.1 v.2)) ≤
    ∑ v ∈ S, overlap z w v := by
  let f (d : ℤ) (v : ℤ × ℤ) := bump e (z v) (w v) d
  calc
    _ ≤ ∑ v ∈ D, (f 3 (v+(0,1)) + f 2 (v+(-1,0)) +
        f 1 (v+(0,-1)) + f 0 (v+(1,0))) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ _
      rw [side_zero]
      have h (a b c d : ℤ) : side e (a+b+c+d) 0 ≤
          side e a 0 + side e b 0 + side e c 0 + side e d 0 := by
        have p (x y : ℤ) : side e (x+y) 0 ≤ side e x 0 + side e y 0 := by
          simpa only [add_zero] using side_add e x y 0 0
        exact (p _ _).trans (add_le_add ((p _ _).trans (add_le_add (p _ _) le_rfl)) le_rfl)
      refine le_trans (le_of_eq ?_) (h (carry (z (x,y+1)) (w (x,y+1)) 3)
        (carry (z (x-1,y)) (w (x-1,y)) 2) (carry (z (x,y-1)) (w (x,y-1)) 1)
        (carry (z (x+1,y)) (w (x+1,y)) 0) |>.trans ?_)
      · simp only [ZA,carry,Pi.add_apply,add_zero]
        congr 1
        abel
      · simp only [f,bump,Prod.mk_add_mk,add_zero,show x + -1 = x-1 by omega,
          show y + -1 = y-1 by omega,le_refl]
    _ ≤ ∑ v ∈ S, (f 3 v + f 2 v + f 1 v + f 0 v) := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (bump_sum _ _ _ 3 (by decide) S hh D _)
        (bump_sum _ _ _ 2 (by decide) S hh D _)) (bump_sum _ _ _ 1 (by decide) S hh D _))
        (bump_sum _ _ _ 0 (by decide) S hh D _)
    _ = _ := by simp only [f,overlap,carry_mass]

end RotorCycles
end
#print axioms RotorCycles.carry_mass
#print axioms RotorCycles.carry_bound
