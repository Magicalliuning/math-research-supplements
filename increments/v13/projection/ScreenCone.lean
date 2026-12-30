import ScreenStar

/-!
A small initial segment from the midpoint of a selected edge stays
in the union of its incident cells. Their cones in the two-dimensional
quotient therefore cover every radial direction from that midpoint.
-/
open V13.Partition Set Filter Topology
noncomputable section
namespace V13.Screen

variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r i j : ι}

def mid (v : ι → E) (i j : ι) := (1/2:ℝ) • v i + (1/2:ℝ) • v j

theorem segment (h : Body (hull v)) (o : v r = 0) (s : Star v r i j) {x : E}
    (hx : x ∈ hull v) :
    ∃ t : Star v r i j, ∃ u : ℝ, 0 < u ∧
      (1-u) • mid v i j + u • x ∈ region v (nodes t.val) := by
  classical
  have mem (k) : v k ∈ hull v := subset_convexHull ℝ _ (mem_range_self k)
  have m : mid v i j ∈ hull v := h.convex (mem i) (mem j)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  let path := fun u : ℝ => (1-u) • mid v i j + u • x
  have c : Continuous path := by unfold path;fun_prop
  have around : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ t : Cell v r,
      path u ∈ region v (nodes t) → mid v i j ∈ region v (nodes t) := by
    apply eventually_all.mpr
    intro t
    by_cases a : mid v i j ∈ region v (nodes t)
    · exact Eventually.of_forall fun _ _ => a
    have cl := (regionCompact v (nodes t)).isClosed
    have out : path 0 ∈ (region v (nodes t))ᶜ := by simpa [path] using a
    exact (c.continuousWithinAt.eventually (cl.isOpen_compl.mem_nhds out)).mono
      fun _ e b => (e b).elim
  have both : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with u lo hi
    exact ⟨lo,hi⟩
  obtain ⟨u,good,pos,small⟩ := (around.and both).exists
  have inside : path u ∈ hull v :=
    h.convex m hx (sub_nonneg.mpr (le_of_lt small)) pos.le (sub_add_cancel _ _)
  rw [← sortedCover h o] at inside
  obtain ⟨t,ht⟩ := mem_iUnion.mp inside
  exact ⟨⟨t,forceBoth o s t (good t ht)⟩,u,pos,ht⟩

def dir (v : ι → E) (i k : ι) := v k - v i

def shadows (ne : i ≠ j) (t : Star v r i j) (z : E) :=
  ∃ u w : ℝ, 0 ≤ u ∧ 0 ≤ w ∧ ∀ f : Form, f (dir v i j)=0 →
    f (z-v i) = u*f (dir v i (a ne t)) + w*f (dir v i (b ne t))

theorem regionShadow (ne : i ≠ j) (t : Star v r i j) {x : E}
    (mem : x ∈ region v (nodes t.val)) : shadows ne t x := by
  have cv : Convex ℝ {z | shadows ne t z} := by
    rintro x ⟨u,w,hu,hw,xe⟩ y ⟨p,q,hp,hq,ye⟩ α β ha hb e
    refine ⟨α*u+β*p,α*w+β*q,by positivity,by positivity,fun f zero => ?_⟩
    rw [show α • x+β • y-v i=α • (x-v i)+β • (y-v i) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,e,one_smul],
      map_add,map_smul,map_smul,xe f zero,ye f zero,smul_eq_mul,smul_eq_mul]
    ring
  refine convexHull_min ?_ cv mem
  rintro _ ⟨k,hk,rfl⟩
  change k ∈ nodes t.val at hk
  rw [four ne] at hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact ⟨0,0,le_rfl,le_rfl,fun _ _ => by simp⟩
  · exact ⟨0,0,le_rfl,le_rfl,fun f h => by simpa only [zero_mul,add_zero,dir] using h⟩
  · exact ⟨1,0,zero_le_one,le_rfl,fun f _ => by simp [dir]⟩
  exact ⟨0,1,le_rfl,zero_le_one,fun f _ => by simp [dir]⟩

theorem directionCover (h : Body (hull v)) (o : v r=0) (ne : i ≠ j)
    (s : Star v r i j) {x : E} (mem : x ∈ hull v) :
    ∃ t : Star v r i j, shadows ne t x := by
  obtain ⟨t,z,pos,w⟩ := segment h o s mem
  obtain ⟨u,y,hu,hy,eq⟩ := regionShadow ne t w
  refine ⟨t,u/z,y/z,div_nonneg hu pos.le,div_nonneg hy pos.le,fun f zero => ?_⟩
  have p := eq f zero
  have e : f (v j)=f (v i) := sub_eq_zero.mp (by rw [← map_sub];exact zero)
  rw [map_sub,map_add,map_smul,map_smul,mid,map_add,map_smul,map_smul,e] at p
  simp only [smul_eq_mul] at p
  rw [map_sub]
  field_simp
  linarith only [p]

end V13.Screen
#print axioms V13.Screen.segment
#print axioms V13.Screen.regionShadow
#print axioms V13.Screen.directionCover
