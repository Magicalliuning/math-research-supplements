import LexCells
import Mathlib.Analysis.Convex.Measure

open Set MeasureTheory
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] {v : ι → E} {x : E} {r : ι} {w : ι → ℝ}
variable {s t : Finset ι} {l : List ι}

theorem apexPositive (hx : x ∈ interior (hull v)) (hw : rep v x w)
    (bestW : best v (r::l) w) : 0 < w r := by
  classical
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨d,hd,_,near⟩ := advance x (x-v r) hε
  let z := x+d • (x-v r)
  obtain ⟨u,hu,_⟩ := bestExists (v:=v) (x:=z) (ball near) []
  let b (i : ι) := ((if i=r then d else 0)+u i)/(1+d)
  have h1 : 0 < 1+d := by positivity
  have ok : rep v x b := by
    refine ⟨fun i => div_nonneg (add_nonneg (by split <;> simp [hd.le]) (hu.1 i)) h1.le,?_,?_⟩
    · unfold b
      rw [← Finset.sum_div,Finset.sum_add_distrib,hu.2.1]
      simp [add_comm d, h1.ne']
    · have eq : point v b = (1+d)⁻¹ • (d • v r + point v u) := by
        unfold point b
        simp only [div_eq_inv_mul,mul_smul,add_smul,ite_smul,zero_smul,
          ← Finset.smul_sum,Finset.sum_add_distrib]
        simp
      rw [eq,hu.2.2,show d • v r+z = (1+d) • x by unfold z; module,inv_smul_smul₀ h1.ne']
  have q := bestW _ (diffPermitted hw ok)
  rw [noGain] at q
  have ub : b r ≤ w r := sub_nonpos.mp q.1
  apply lt_of_lt_of_le _ ub
  unfold b
  rw [if_pos rfl]
  exact div_pos (add_pos_of_pos_of_nonneg hd (hu.1 r)) h1

omit [Fintype ι] in
theorem spanFull (ai : AffineIndependent ℝ (fun i : s => v i.val)) :
    (interior (region v s)).Nonempty ↔ s.card = 4 := by
  have rng : range (fun i : s => v i.val) = v '' (s:Set ι) := by
    ext y; constructor
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,h,rfl⟩; exact ⟨⟨i,h⟩,rfl⟩
  rw [region,interior_convexHull_nonempty_iff_affineSpan_eq_top,← rng,
    ai.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp [E]

theorem overlap [DecidableEq ι] (all : ∀ i, i ∈ l) (hs : active v l s) (ht : active v l t) :
    region v s ∩ region v t = region v (s ∩ t) := by
  ext x
  refine ⟨fun h => common all hs ht h.1 h.2,fun h => ⟨?_,?_⟩⟩
  · exact convexHull_mono (image_mono (show (↑(s ∩ t) : Set ι) ⊆ s by
      intro i h'; exact (Finset.mem_inter.mp h').1)) h
  · exact convexHull_mono (image_mono (show (↑(s ∩ t) : Set ι) ⊆ t by
      intro i h'; exact (Finset.mem_inter.mp h').2)) h

theorem notFull {A : Set E} (cv : Convex ℝ A) (empty : ¬(interior A).Nonempty) :
    volume A = 0 :=
  measure_mono_null (show A ⊆ frontier A from fun x hx =>
    ⟨subset_closure hx,fun h => empty ⟨x,h⟩⟩) (cv.addHaar_frontier volume)

theorem separate [DecidableEq ι] (all : ∀ i, i ∈ l)
    (hs : active v l s) (ht : active v l t)
    (cs : s.card = 4) (ct : t.card = 4) (ne : s ≠ t) :
    AEDisjoint volume (region v s) (region v t) := by
  change volume (region v s ∩ region v t) = 0
  rw [overlap all hs ht]
  apply notFull (convex_convexHull _ _)
  have sub : s ∩ t ⊆ s := Finset.inter_subset_left
  let inc : ↥(s ∩ t) ↪ ↥s := ⟨fun i => ⟨i.val,sub i.property⟩,fun _ _ e =>
    Subtype.ext (congrArg (fun a : ↥s => a.val) e)⟩
  have ai : AffineIndependent ℝ (fun i : ↥(s ∩ t) => v i.val) :=
    (independent all hs).comp_embedding inc
  intro full
  have c := (spanFull ai).mp full
  exact ne ((Finset.eq_of_subset_of_card_le sub (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))

def triangulation (v : ι → E) (r : ι) (s : Finset ι) : Prop :=
  r ∈ s ∧ active v (r::Finset.univ.toList) s ∧ s.card = 4

omit [Fintype ι] in
theorem regionCompact (v : ι → E) (s : Finset ι) : IsCompact (region v s) :=
  (s.finite_toSet.image v).isCompact_convexHull ℝ

omit [Fintype ι] in
theorem regionSub (v : ι → E) (s : Finset ι) : region v s ⊆ hull v :=
  convexHull_mono (image_subset_range _ _)

abbrev Cells (v : ι → E) (r : ι) := {s : Finset ι // triangulation v r s}
abbrev Flat (v : ι → E) := {s : Finset ι // ¬(interior (region v s)).Nonempty}
def assembled (v : ι → E) (r : ι) := ⋃ s : Cells v r, region v s.val
def thin (v : ι → E) := ⋃ s : Flat v, region v s.val

theorem closedAssembled (v : ι → E) (r : ι) : IsClosed (assembled v r) :=
  (isCompact_iUnion (fun s : Cells v r => regionCompact v s.val)).isClosed

theorem thinNull (v : ι → E) : volume (thin v) = 0 :=
  measure_iUnion_null (fun s : Flat v =>
    notFull (A := region v s.val) (convex_convexHull _ _) s.property)

theorem chartInterior (r : ι) : interior (hull v) \ assembled v r ⊆ thin v := by
  rintro x ⟨hx,out⟩
  obtain ⟨w,p,b⟩ := bestExists (v:=v) (x:=x) (interior_subset hx) (r::Finset.univ.toList)
  have mem : x ∈ region v (keys w) := memRegion.mpr ⟨w,p,selected p⟩
  have a : active v (r::Finset.univ.toList) (keys w) := ⟨x,w,p,b,rfl⟩
  have non : ¬(interior (region v (keys w))).Nonempty := by
    intro full
    have n := (spanFull (independent (by simp) a)).mp full
    let S : Cells v r := ⟨keys w,(keys_iff _).mpr (apexPositive hx p b),a,n⟩
    exact out (mem_iUnion.mpr ⟨S,mem⟩)
  let F : Flat v := ⟨keys w,non⟩
  exact mem_iUnion.mpr ⟨F,mem⟩

theorem cover (h : Body (hull v)) (r : ι) :
    (⋃ s : Cells v r, region v s.val) = hull v := by
  have cl := closedAssembled v r
  have all : interior (hull v) ⊆ assembled v r := by
    intro x hx
    by_contra out
    have pos := (isOpen_interior.sdiff cl).measure_pos volume
      (show (interior (hull v) \ assembled v r).Nonempty from ⟨x,hx,out⟩)
    exact pos.ne' (measure_mono_null (chartInterior r) (thinNull v))
  refine Subset.antisymm (iUnion_subset fun s : Cells v r => regionSub v s.val) ?_
  have z := closure_minimal all cl
  rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.full,
    h.compact.isClosed.closure_eq] at z
  exact z

end V13.Partition
