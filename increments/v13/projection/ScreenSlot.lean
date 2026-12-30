import ScreenRay
import ScreenLayer

/-! A generic plane through a selected edge cuts at most one open
incident sector on each side of that edge in the plane. -/
open V13.Partition Set
open scoped Classical
noncomputable section
namespace V13.Screen
variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r i j : ι}
  {f g : Form} {ne : i ≠ j} {t : Star v r i j} {c : ℝ}

def fa (ne : i ≠ j) (t : Star v r i j) (f : Form) := f (dir v i (a ne t))
def fb (ne : i ≠ j) (t : Star v r i j) (f : Form) := f (dir v i (b ne t))
def sector (ne : i ≠ j) (t : Star v r i j) (f : Form) := fa ne t f * fb ne t f < 0
def clean (v : ι → E) (r : ι) {i j : ι} (ne : i ≠ j) (f : Form) :=
  ∀ t : Star v r i j, fa ne t f ≠ 0 ∧ fb ne t f ≠ 0
def slot (ne : i ≠ j) (t : Star v r i j) (f g : Form) (c : ℝ) :=
  ∃ u w : ℝ, 0 < u ∧ 0 < w ∧ f (ray ne t u w)=0 ∧ g (ray ne t u w)=c

theorem evalRay (ne : i ≠ j) (t : Star v r i j) (f : Form) (u w : ℝ) :
    f (ray ne t u w) = u*fa ne t f+w*fb ne t f := by
  rw [ray,map_add,map_smul,map_smul];rfl

theorem rayScale (ne : i ≠ j) (t : Star v r i j) (z u w : ℝ) :
    ray ne t (z*u) (z*w) = z • ray ne t u w := by rw [ray,ray,mul_smul,mul_smul,smul_add]

theorem slot.unique (o : v r=0) (pair : QuotientPair (dir v i j) f g)
    {s : Star v r i j} (hs : slot ne s f g c) (ht : slot ne t f g c) : s=t := by
  obtain ⟨u,w,hu,hw,l,q⟩ := hs
  obtain ⟨y,z,hy,hz,h,e⟩ := ht
  exact sameSector o ne pair hu hw hy hz l h (q.trans e.symm)

theorem slot.scale {z : ℝ} (p : slot ne t f g c) (hz : 0 < z) : slot ne t f g (z*c) := by
  obtain ⟨u,w,hu,hw,l,q⟩ := p
  refine ⟨z*u,z*w,mul_pos hz hu,mul_pos hz hw,?_,?_⟩
  · rw [rayScale,map_smul,l,smul_zero]
  rw [rayScale,map_smul,q,smul_eq_mul]

theorem slot.nonzero (o : v r=0) (pair : QuotientPair (dir v i j) f g)
    (p : slot ne t f g c) : c ≠ 0 := by
  obtain ⟨u,w,hu,hw,l,q⟩ := p
  exact q ▸ rayNonzero o ne pair hu hw l

theorem sector.slot (o : v r=0) (pair : QuotientPair (dir v i j) f g)
    (h : sector ne t f) : ∃ c : ℝ, c ∈ ({-1,1} : Finset ℝ) ∧ Screen.slot ne t f g c := by
  have init : ∃ c, Screen.slot ne t f g c := by
    rcases mul_neg_iff.mp h with ⟨hp,hq⟩|⟨hp,hq⟩
    · refine ⟨_, -fb ne t f,fa ne t f,neg_pos.mpr hq,hp,?_,rfl⟩
      rw [evalRay];ring
    refine ⟨_,fb ne t f,-fa ne t f,hq,neg_pos.mpr hp,?_,rfl⟩
    rw [evalRay];ring
  obtain ⟨c,hc⟩ := init
  have nz := hc.nonzero o pair
  rcases nz.lt_or_gt with lt|gt
  · have p := hc.scale (inv_pos.mpr (neg_pos.mpr lt))
    rw [inv_neg,neg_mul,inv_mul_cancel₀ nz] at p
    exact ⟨_,by simp,p⟩
  have p := hc.scale (inv_pos.mpr gt)
  rw [inv_mul_cancel₀ nz] at p
  exact ⟨_,by simp,p⟩

theorem slot.inHull (body : Body (hull v)) (p : slot ne t f g c) :
    ∃ z ∈ hull v, ∃ w : ℝ, 0 < w ∧ f (z-v i)=0 ∧ g (z-v i)=w*c := by
  obtain ⟨u,w,hu,hw,l,q⟩ := p
  let z := (u/(u+w)) • v (a ne t) + (w/(u+w)) • v (b ne t)
  have pos := add_pos hu hw
  have ab : u/(u+w)+w/(u+w)=1 := by rw [← add_div,div_self pos.ne']
  have mem (k) : v k ∈ hull v := subset_convexHull ℝ _ (mem_range_self _)
  have e : z-v i = (1/(u+w)) • ray ne t u w := by
    unfold z
    rw [ray,dir,dir,smul_add,← mul_smul,← mul_smul,one_div,inv_mul_eq_div,inv_mul_eq_div,
      smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ab,one_smul]
  refine ⟨z,body.convex (mem _) (mem _) (div_nonneg hu.le pos.le) (div_nonneg hw.le pos.le) ab,_,one_div_pos.mpr pos,
    by rw [e,map_smul,l,smul_zero],?_⟩
  rw [e,map_smul,q,smul_eq_mul]

theorem maxTwo (o : v r=0) (pair : QuotientPair (dir v i j) f g) :
    (Finset.univ.filter (fun t : Star v r i j => sector ne t f)).card ≤ 2 := by
  let U := Finset.univ.filter (fun t : Star v r i j => sector ne t f)
  have ex : ∀ t ∈ U, ∃ c : ℝ, c ∈ ({-1,1} : Finset ℝ) ∧ slot ne t f g c :=
    fun _ h => (Finset.mem_filter.mp h).2.slot o pair
  choose! T hT e using ex
  have b : U.card ≤ ({-1,1} : Finset ℝ).card :=
    Finset.card_le_card_of_injOn T (fun t h => hT t h) (by
      intro a ha b hb eq
      have s := e a ha
      change T a = T b at eq
      rw [eq] at s
      exact s.unique o pair (e b hb))
  exact b.trans (by norm_num [Finset.card_insert_of_notMem])

end V13.Screen
#print axioms V13.Screen.sector.slot
#print axioms V13.Screen.slot.inHull
#print axioms V13.Screen.maxTwo
