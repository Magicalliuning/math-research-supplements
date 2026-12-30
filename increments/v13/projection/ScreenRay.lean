import ScreenCone

/-!
Different open sectors at the same selected edge have disjoint rays
in the quotient. This uses uniqueness of the lexicographic coefficients.
-/
open V13.Partition
noncomputable section
namespace V13.Screen

variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r i j : ι}

def stroke (ne : i ≠ j) (t : Star v r i j) (u w : ℝ) :=
  u • (spike (a ne t)-spike i) + w • (spike (b ne t)-spike i)

def ray (ne : i ≠ j) (t : Star v r i j) (u w : ℝ) :=
  u • dir v i (a ne t) + w • dir v i (b ne t)

variable {u w y z : ℝ}

theorem strokeSum (ne : i ≠ j) (t : Star v r i j) (u w : ℝ) :
    ∑ k, stroke ne t u w k = 0 := by
  simp only [stroke,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,spikeUnit]
  ring

theorem strokePoint (ne : i ≠ j) (t : Star v r i j) (u w : ℝ) :
    point v (stroke ne t u w) = ray ne t u w := by
  simp only [stroke,point,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,← Finset.smul_sum]
  change u • point v (spike (a ne t)-spike i) + w • point v (spike (b ne t)-spike i) = _
  rw [stepPoint,stepPoint];rfl

theorem strokeOutside (ne : i ≠ j) (t : Star v r i j) {k : ι} (h : k ∉ nodes t.val) :
    stroke ne t u w k = 0 := by
  have ni : k ≠ i := fun e => h (e.symm ▸ t.property.1)
  have na : k ≠ a ne t := fun e => h (e.symm ▸ (leftMem ne t).2.2)
  have nb : k ≠ b ne t := fun e => h (e.symm ▸ (rightMem ne t).2.2)
  simp [stroke,spike,ni,na,nb]

theorem strokeNN (ne : i ≠ j) (t : Star v r i j) {k : ι} (n : k ≠ i)
    (hu : 0 ≤ u) (hw : 0 ≤ w) : 0 ≤ stroke ne t u w k := by
  simp only [stroke,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,spike,Pi.single_apply]
  split_ifs <;> simp_all only [sub_zero,mul_one,mul_zero,add_zero,zero_add] <;> linarith

theorem strokeA (ne : i ≠ j) (t : Star v r i j) :
    stroke ne t u w (a ne t) = u := by
  simp [stroke,spike,(leftMem ne t).2.1,(pairSpec ne t).1]

theorem strokeB (ne : i ≠ j) (t : Star v r i j) :
    stroke ne t u w (b ne t) = w := by
  simp [stroke,spike,(rightMem ne t).2.1,(pairSpec ne t).1.symm]

theorem rayInject (o : v r=0) (ne : i ≠ j) {s t : Star v r i j}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {c : ℝ} (eq : ray ne s u w - ray ne t y z = c • dir v i j) :
    ∀ k, k ≠ i → k ≠ j → stroke ne s u w k = stroke ne t y z k := by
  let d := stroke ne s u w - stroke ne t y z - c • (spike j-spike i)
  have off {k} (ni : k ≠ i) (nj : k ≠ j) :
      d k=stroke ne s u w k - stroke ne t y z k := by simp [d,spike,ni,nj]
  have mass : ∑ k, d k=0 := by
    unfold d
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,strokeSum,
      ← Finset.mul_sum,spikeUnit]
    ring
  have zero : point v d=0 := by
    have sub (a b : ι → ℝ) : point v (a-b) = point v a - point v b := by
      simp only [point,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    have sc (a : ι → ℝ) : point v (c • a)= c • point v a := by
      simp only [point,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
    unfold d
    rw [sub,sub,sc,strokePoint,strokePoint,stepPoint,eq,dir,sub_self]
  have d0 : d=0 := by
    refine signedUnique (s:=t.val) (t:=s.val) o mass zero ?_ ?_
    · intro k h
      have ni : k ≠ i := fun e => h (e.symm ▸ t.property.1)
      have nj : k ≠ j := fun e => h (e.symm ▸ t.property.2)
      rw [off ni nj,strokeOutside ne t h,sub_zero]
      exact strokeNN ne s ni hu hw
    intro k h
    have ni : k ≠ i := fun e => h (e.symm ▸ s.property.1)
    have nj : k ≠ j := fun e => h (e.symm ▸ s.property.2)
    rw [off ni nj,strokeOutside ne s h,zero_sub]
    exact neg_nonpos.mpr (strokeNN ne t ni hy hz)
  intro k ni nj
  apply sub_eq_zero.mp
  rw [← off ni nj,d0];rfl

structure QuotientPair (e : E) (f g : Form) : Prop where
  left : f e=0
  right : g e=0
  line : ∀ x, f x=0 → g x=0 → ∃ c : ℝ, x=c • e

variable {f g : Form}

theorem QuotientPair.symm {e : E} (h : QuotientPair e f g) : QuotientPair e g f :=
  ⟨h.right,h.left,fun x a b => h.line x b a⟩

theorem rayNonzero (o : v r=0) (ne : i ≠ j) {s : Star v r i j}
    (pair : QuotientPair (dir v i j) f g) (hu : 0 < u) (hw : 0 < w)
    (eq : f (ray ne s u w)=0) : g (ray ne s u w) ≠ 0 := by
  intro z
  obtain ⟨c,h⟩ := pair.line _ eq z
  have e : ray ne s u w-ray ne s 0 0 = c • dir v i j := by simpa [ray] using h
  have k := rayInject o ne hu.le hw.le le_rfl le_rfl e
    (a ne s) (leftMem ne s).2.1 (leftMem ne s).1
  rw [strokeA,strokeA] at k
  exact hu.ne' k

theorem sameSector (o : v r=0) (ne : i ≠ j) {s t : Star v r i j}
    (pair : QuotientPair (dir v i j) f g) (hu : 0 < u) (hw : 0 < w)
    (hy : 0 < y) (hz : 0 < z) (hs : f (ray ne s u w)=0) (ht : f (ray ne t y z)=0)
    (e : g (ray ne s u w) = g (ray ne t y z)) : s=t := by
  obtain ⟨c,h⟩ := pair.line (ray ne s u w-ray ne t y z)
    (by rw [map_sub,hs,ht,sub_zero]) (by rw [map_sub,e,sub_self])
  have k := rayInject o ne hu.le hw.le hy.le hz.le h
  have ma : a ne s ∈ nodes t.val := by
    by_contra no
    have r := k (a ne s) (leftMem ne s).2.1 (leftMem ne s).1
    rw [strokeA,strokeOutside ne t no] at r
    exact hu.ne' r
  have mb : b ne s ∈ nodes t.val := by
    by_contra no
    have r := k (b ne s) (rightMem ne s).2.1 (rightMem ne s).1
    rw [strokeB,strokeOutside ne t no] at r
    exact hw.ne' r
  refine Subtype.ext (cellExt (Finset.eq_of_subset_of_card_le ?_ ?_))
  · rw [four ne s]
    exact Finset.insert_subset t.property.1 (Finset.insert_subset t.property.2
      (Finset.insert_subset ma (Finset.singleton_subset_iff.mpr mb)))
  rw [size,size]

end V13.Screen
#print axioms V13.Screen.rayInject
#print axioms V13.Screen.rayNonzero
#print axioms V13.Screen.sameSector
