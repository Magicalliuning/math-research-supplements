import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
A finite weighted last-exit inequality for A402155. Liuning Peng
(@Magicalliuning) with OpenAI Codex. Apache-2.0.
The following compass definitions and local lemmas are from @kamn's
proof of oeis-a402155.R1.H1, lines 225-227, 235-237, 246-301 and 318-328,
lefttosolve2/open-math-agents at 2297210169477f398f5c13ab96d9801c164cf052.
Namespace changed. Omitted a redundant tactic. The injectivity and cut arguments below adapt the
same file's strip argument to a closed finite dual rectangle.
-/
namespace RotorDual
open Finset
abbrev Pt := ℤ × ℤ
/-- A dual edge, coded by its base face and whether its dual direction is horizontal. -/
abbrev Edge := Bool × Pt
def edgeTip : Edge → Pt
  | (true,(x,y)) => (x+1,y)
  | (false,(x,y)) => (x,y+1)
def sw (v : Pt) : Pt := (v.1-1,v.2-1)
def se (v : Pt) : Pt := (v.1,v.2-1)
def ne (v : Pt) : Pt := v
def nw (v : Pt) : Pt := (v.1-1,v.2)

inductive Compass | south | east | north | west deriving DecidableEq
open Compass

def incident (v : Pt) : Compass → Edge
  | south => (true, sw v)
  | east  => (false,se v)
  | north => (true, nw v)
  | west  => (false,sw v)

def neighbor (v : Pt) : Compass → Pt
  | south => (v.1,v.2-1)
  | east  => (v.1+1,v.2)
  | north => (v.1,v.2+1)
  | west  => (v.1-1,v.2)

def opposite : Compass → Compass
  | south => north
  | east => west
  | north => south
  | west => east

def lastDir (side : Bool) (u : ℕ) : Compass :=
  if u%4=0 then (if side then west else east)
  else if u%4=1 then south
  else if u%4=2 then (if side then east else west) else north

def faceMark (side : Bool) (u : ℕ) (p : Pt) : Pt :=
  if u%4=0 then (if side then sw p else se p)
  else if u%4=1 then (if side then se p else sw p)
  else if u%4=2 then (if side then ne p else nw p)
  else if side then nw p else ne p

def touching (s : Finset Pt) (e : Edge) : Prop := e.2 ∈ s ∨ edgeTip e ∈ s

def boundary (s : Finset Pt) (e : Edge) : Prop := ¬ (e.2 ∈ s ↔ edgeTip e ∈ s)

theorem incident_ends (p : Pt) (d : Compass) :
    incident (neighbor p d) (opposite d) = incident p d := by
  cases d <;> simp [incident,neighbor,opposite,sw,se,nw]

theorem incident_classify {p q : Pt} {d e : Compass} (h : incident p d = incident q e) :
    (p=q ∧ d=e) ∨ (q=neighbor p d ∧ e=opposite d) := by
  rcases p with ⟨x,y⟩; rcases q with ⟨a,b⟩
  cases d <;> cases e <;> simp_all [incident,neighbor,opposite,sw,se,nw]

theorem marker_adjacent (side : Bool) (u : ℕ) (v : Pt) :
    faceMark side u v = (incident v (lastDir side u)).2 ∨
    faceMark side u v = edgeTip (incident v (lastDir side u)) := by
  rcases v with ⟨x,y⟩; have h := Nat.mod_lt u (by decide : 0<4)
  interval_cases z : u%4 <;> cases side <;>
    simp [faceMark,lastDir,z,incident,edgeTip,sw,se,nw,ne]
/-- A binary labeling around a vertex cannot change on only one side. -/
theorem boundary_another (s : Finset Pt) (v : Pt) (d : Compass)
    (h : boundary s (incident v d)) :
    ∃ e : Compass, e ≠ d ∧ boundary s (incident v e) := by
  classical
  rcases v with ⟨x,y⟩
  by_contra bad
  have stay (e : Compass) (ne : e≠d) : ¬ boundary s (incident (x,y) e) :=
    fun cut => bad ⟨e,ne,cut⟩
  have a := stay south; have b := stay east; have c := stay north; have f := stay west
  cases d <;> simp [boundary,incident,edgeTip,sw,se,nw] at h a b c f <;> tauto

def verts (R : ℤ) := Icc (1-R) R ×ˢ Icc (1:ℤ) R
def faces (R : ℤ) := Icc (-R) R ×ˢ Icc (0:ℤ) R
def hedges (R : ℤ) : Finset Edge := {true} ×ˢ Icc (-R) (R-1) ×ˢ Icc (0:ℤ) R
def vedges (R : ℤ) : Finset Edge := {false} ×ˢ Icc (-R) R ×ˢ Icc (0:ℤ) (R-1)
def edges (R : ℤ) := hedges R ∪ vedges R

variable {R : ℤ}

theorem disjoint_hv (R : ℤ) : Disjoint (hedges R) (vedges R) := by
  rw [disjoint_left]
  simp [hedges,vedges]

theorem counts (hR : 1 ≤ R) :
    (edges R).card + 1 = (verts R).card + (faces R).card := by
  rw [edges, card_union_of_disjoint (disjoint_hv _)]
  simp only [verts,faces,hedges,vedges,card_product,card_singleton,one_mul,Int.card_Icc]
  have ha : (R-1+1- -R).toNat = 2*R.toNat := by omega
  have hb : (R+1-0).toNat = R.toNat+1 := by omega
  have hc : (R+1- -R).toNat = 2*R.toNat+1 := by omega
  have hd : (R-1+1-0).toNat = R.toNat := by omega
  have he : (R+1-(1-R)).toNat = 2*R.toNat := by omega
  have hf : (R+1-1).toNat = R.toNat := by omega
  rw [ha,hb,hc,hd,he,hf]
  ring

theorem incident_mem {v : Pt} (hv : v ∈ verts R) (d : Compass) : incident v d ∈ edges R := by
  rcases v with ⟨x,y⟩
  cases d <;> simp [verts,edges,hedges,vedges,incident,sw,se,nw] at * <;> omega

private theorem crossing {s : Finset Pt} {r : Pt} (valid : s ⊆ faces R)
    (hr : r ∈ faces R) (miss : r ∉ s) (hs : s.Nonempty) :
    ∃ e ∈ edges R, boundary s e := by
  rcases r with ⟨a,b⟩
  let dist (p : Pt) := |p.1-a| + |p.2-b|
  obtain ⟨⟨x,y⟩,h,least⟩ := s.exists_min_image dist hs
  have vf := valid h
  simp only [faces,mem_product,mem_Icc] at hr vf
  by_cases u : x<a
  · refine ⟨(true,x,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mp h)
    simp only [edgeTip,dist,abs_of_nonpos (show x+1-a≤0 by omega),
      abs_of_nonpos (show x-a≤0 by omega)] at t
    omega
  by_cases l : a<x
  · refine ⟨(true,x-1,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mpr (by simpa [edgeTip] using h))
    simp only [dist,abs_of_nonneg (show 0≤x-1-a by omega),
      abs_of_nonneg (show 0≤x-a by omega)] at t
    omega
  by_cases u' : y<b
  · refine ⟨(false,x,y),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mp h)
    simp only [edgeTip,dist,abs_of_nonpos (show y+1-b≤0 by omega),
      abs_of_nonpos (show y-b≤0 by omega)] at t
    omega
  by_cases l' : b<y
  · refine ⟨(false,x,y-1),by simp [edges,hedges,vedges]; omega,fun eq => ?_⟩
    have t := least _ (eq.mpr (by simpa [edgeTip] using h))
    simp only [dist,abs_of_nonneg (show 0≤y-1-b by omega),
      abs_of_nonneg (show 0≤y-b by omega)] at t
    omega
  exact (miss (by rwa [show a=x by omega,show b=y by omega])).elim

def Ranked (R : ℤ) (d : Pt → Compass) (rank : Pt → ℤ) : Prop :=
  ∀ v ∈ verts R, neighbor v (d v) ∈ verts R → rank v < rank (neighbor v (d v))

def chosen (d : Pt → Compass) (v : Pt) := incident v (d v)
def free (R : ℤ) (d : Pt → Compass) := edges R \ (verts R).image (chosen d)

variable {d : Pt → Compass} {rank : Pt → ℤ}

theorem chosen_inj (grow : Ranked R d rank) :
    Set.InjOn (chosen d) (verts R : Set Pt) := by
  intro p hp q hq eq
  rcases incident_classify eq with ⟨r,_⟩|⟨r,_⟩
  · exact r
  rcases incident_classify eq.symm with ⟨r,_⟩|⟨t,_⟩
  · exact r.symm
  have l := grow p hp (r ▸ hq)
  have h := grow q hq (t ▸ hp)
  rw [←r] at l
  rw [←t] at h
  exact (l.not_ge h.le).elim

theorem free_crossing {s : Finset Pt} {r : Pt} (grow : Ranked R d rank)
    (valid : s ⊆ faces R) (hr : r ∈ faces R) (miss : r ∉ s) (hs : s.Nonempty) :
    ∃ e ∈ free R d, boundary s e := by
  classical
  by_contra bad
  have claimed (e : Edge) (he : e ∈ edges R) (h : boundary s e) :
      ∃ v ∈ verts R, chosen d v=e := by
    by_contra no
    exact bad ⟨e,mem_sdiff.mpr ⟨he,fun t => no (mem_image.mp t)⟩,h⟩
  let cut := (verts R).filter fun v => boundary s (chosen d v)
  obtain ⟨e,he,be⟩ := crossing valid hr miss hs
  obtain ⟨v,hv,ve⟩ := claimed e he be
  have nc : cut.Nonempty := ⟨v,mem_filter.mpr ⟨hv,ve ▸ be⟩⟩
  obtain ⟨p,pc,least⟩ := cut.exists_min_image rank nc
  obtain ⟨hp,cp⟩ := mem_filter.mp pc
  obtain ⟨a,other,bd⟩ := boundary_another s p (d p) cp
  obtain ⟨w,hw,we⟩ := claimed _ (incident_mem hp a) bd
  have wc : w ∈ cut := mem_filter.mpr ⟨hw,we ▸ bd⟩
  have lo := least w wc
  rcases incident_classify we with ⟨eq,dd⟩|⟨eq,_⟩
  · subst w; exact other dd.symm
  · have hi := grow w hw (eq ▸ hp)
    rw [←eq] at hi
    exact hi.not_ge lo

end RotorDual
#print axioms RotorDual.free_crossing
