import ScreenSign

/-!
A system of linear inequalities in one auxiliary planar vector per
label. Along each pair the assembled contributions are nonnegative.
-/
open V13.Partition
open scoped Classical
noncomputable section
namespace V13.Screen
variable {ι : Type}

def proper (p : ι → Plan) := ∀ i j k, i ≠ j → k ≠ i → k ≠ j → area (p i) (p j) (p k) ≠ 0
def internal (p : ι → Plan) (i j : ι) :=
  ∃ k l, area (p i) (p j) (p k) < 0 ∧ 0 < area (p i) (p j) (p l)
def tested (p u : ι → Plan) (b : ℝ) :=
  ∀ i j, i ≠ j →
    (internal p i j → 0 ≤ gap b (p i) (p j) (u i) (u j)) ∧
    (¬internal p i j → gap b (p i) (p j) (u i) (u j) ≤ 0)

def projected (x y : Form) (v : ι → E) : ι → Plan := fun i => image x y (v i)
def normal (x y : Form) (v : ι → E) (i j : ι) : Form :=
  (x (v j)-x (v i)) • y - (y (v j)-y (v i)) • x

theorem turnArea (x y : Form) (v : ι → E) (i j k : ι) :
    normal x y v i j (dir v i k) =
    area (projected x y v i) (projected x y v j) (projected x y v k) := by
  simp only [normal,dir,projected,image,area,cross,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,map_sub]
  ring

theorem normalZero (x y : Form) (v : ι → E) (i j : ι) :
    normal x y v i j (dir v i j)=0 := by rw [turnArea];unfold area cross;ring

theorem sides (x y : Form) (v : ι → E) (i j : ι) :
    twoSides v i (normal x y v i j) ↔ internal (projected x y v) i j := by
  simp only [twoSides,internal,turnArea]

variable [LinearOrder ι]

def piece (p u : ι → Plan) (bound : ℝ) (S : Finset ι) (i j : ι) :=
  if i ∈ S ∧ j ∈ S ∧ i ≠ j then
    -gap bound (p i) (p j) (u i) (u j) /
      ∏ k ∈ (S.erase i).erase j, area (p i) (p j) (p k)
  else 0

variable [Fintype ι] {v : ι → E} {r i j : ι} {x y : Form}

theorem cleanNormal (ne : i ≠ j) (h : proper (projected x y v)) :
    clean v r ne (normal x y v i j) := by
  intro t
  rw [fa,fb,turnArea,turnArea]
  exact ⟨h _ _ _ ne (leftMem ne t).2.1 (leftMem ne t).1,
    h _ _ _ ne (rightMem ne t).2.1 (rightMem ne t).1⟩

theorem starEval (ne : i ≠ j) (t : Star v r i j) (x y : Form) (u : ι → Plan) (b : ℝ) :
    |signedWeight v t.val.val| * piece (projected x y v) u b (nodes t.val) i j =
      stress ne (normal x y v i j) t *
      gap b (projected x y v i) (projected x y v j) (u i) (u j) := by
  rw [piece,if_pos ⟨t.property.1,t.property.2,ne⟩,
    show ((nodes t.val).erase i).erase j = _ from (pairSpec ne t).2,
    Finset.prod_pair (pairSpec ne t).1,stress,fa,fb,turnArea,turnArea]
  ring

theorem sumAtPair (body : Body (hull v)) (o : v r=0) (good : proper (projected x y v))
    {u : ι → Plan} {b : ℝ} (ok : tested (projected x y v) u b) (i j : ι) :
    0 ≤ ∑ t : Cell v r,
      |signedWeight v t.val| * piece (projected x y v) u b (nodes t) i j := by
  by_cases ne : i=j
  · subst j;simp [piece]
  let H := fun t : Cell v r =>
    |signedWeight v t.val| * piece (projected x y v) u b (nodes t) i j
  let C := fun t : Cell v r => i ∈ nodes t ∧ j ∈ nodes t
  let G := gap b (projected x y v i) (projected x y v j) (u i) (u j)
  have sumOn : (∑ t : Cell v r, H t) =
      (∑ t : Star v r i j, stress ne (normal x y v i j) t) * G := by
    have e := Fintype.sum_subtype_add_sum_subtype C H
    have z : ∑ t : {t : Cell v r // ¬C t}, H t = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have bad : ¬ (i ∈ nodes t.val ∧ j ∈ nodes t.val ∧ i ≠ j) :=
        fun q => t.property ⟨q.1,q.2.1⟩
      simp only [H,piece,if_neg bad,mul_zero]
    rw [z,add_zero] at e
    rw [← e,Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => starEval ne t x y u b
  change 0 ≤ ∑ t : Cell v r, H t
  rw [sumOn]
  by_cases d : internal (projected x y v) i j
  · exact mul_nonneg (nonnegative body o (normalZero x y v i j) (cleanNormal ne good)
      ((sides _ _ _ _ _).mpr d)) ((ok _ _ ne).1 d)
  exact mul_nonneg_of_nonpos_of_nonpos
    (nonpositive ne (mt (sides x y v i j).mp d) r) ((ok _ _ ne).2 d)

end V13.Screen
#print axioms V13.Screen.turnArea
#print axioms V13.Screen.starEval
#print axioms V13.Screen.sumAtPair
