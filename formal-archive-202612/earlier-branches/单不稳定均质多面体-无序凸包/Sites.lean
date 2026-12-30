import FiniteCone
import Mathlib.Analysis.Convex.KreinMilman

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

def pp (a : Plane) : P := ⟨a.1,a.2⟩
def det (a b c : Plane) : ℝ := turn (pp a) (pp b) (pp c)
def sites (S : Set Plane) := (convexHull ℝ S).extremePoints ℝ
def full (S : Set Plane) :=
  ∃ a ∈ convexHull ℝ S, ∃ b ∈ convexHull ℝ S, ∃ c ∈ convexHull ℝ S, det a b c ≠ 0

variable {S : Set Plane}

theorem ppInj : Function.Injective pp := fun _ _ h => congrArg xy h
theorem sitesSub : sites S ⊆ S := extremePoints_convexHull_subset
theorem finiteSites (fin : S.Finite) : (sites S).Finite := fin.subset sitesSub

theorem rebuild (fin : S.Finite) :
    convexHull ℝ (sites S) = convexHull ℝ S := by
  rw [← (finiteSites fin |>.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints (fin.isCompact_convexHull ℝ) (convex_convexHull _ _)

theorem expose {a : Plane} (fin : S.Finite) (ha : a ∈ sites S) :
    ∃ f : Plane →ₗ[ℝ] ℝ, ∀ b ∈ sites S, b≠a → f a < f b := by
  have outside : a ∉ convexHull ℝ (sites S \ {a}) := by
    have sub : sites S \ {a} ⊆ (convexHull ℝ S) \ {a} :=
      Set.sdiff_subset_sdiff_left (sitesSub.trans (subset_convexHull ℝ S))
    exact fun h => ((convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp
      ha).2 (convexHull_mono sub h)
  obtain ⟨f,r,p,q⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (((finiteSites fin).sdiff).isCompact_convexHull ℝ).isClosed outside
  exact ⟨f.toLinearMap,fun b hb ne => p.trans (q _ (subset_convexHull ℝ _ ⟨hb,ne⟩))⟩

theorem cycle (a b c : Plane) : det a b c=det b c a := (Border.rotate _ _ _).symm
theorem swap (a b c : Plane) : det a b c= -det a c b := by
  simp only [det,turn];ring

theorem extSide (a b : Plane) (h : ∀ c ∈ S, 0≤det a b c) :
    ∀ c ∈ convexHull ℝ S, 0≤det a b c := by
  have cv : Convex ℝ {c | 0≤det a b c} := by
    intro p hp q hq u v hu hv eq
    have e : det a b (u • p+v • q)=u*det a b p+v*det a b q := by
      rw [show u=1-v by linarith];simp [det,turn,pp];ring
    change 0≤det _ _ _
    rw [e]
    exact add_nonneg (mul_nonneg hu hp) (mul_nonneg hv hq)
  exact fun _ hc => convexHull_min (fun p hp => h p hp) cv hc

theorem extZero (a b : Plane) (h : ∀ c ∈ S, det a b c=0) :
    ∀ c ∈ convexHull ℝ S, det a b c=0 := by
  intro c hc
  have u := extSide a b (S:=S) (fun z hz => (h z hz).ge) c hc
  have v := extSide b a (S:=S) (fun z hz => by rw [cycle,swap,h z hz,neg_zero]) c hc
  rw [cycle,swap] at v
  linarith

theorem triple (fin : S.Finite) (dim : full S) :
    ∃ a ∈ sites S, ∃ b ∈ sites S, ∃ c ∈ sites S, det a b c ≠ 0 := by
  by_contra! h
  obtain ⟨a,A,b,B,c,C,ne⟩ := dim
  rw [← rebuild fin] at A B C
  apply ne
  rw [cycle]
  refine extZero b c ?_ a A
  intro x hx
  rw [cycle]
  refine extZero c x ?_ b B
  intro y hy
  rw [cycle]
  exact extZero x y (h x hx y hy) c C

theorem distinct {a b c : Plane} (h : det a b c ≠ 0) :
    a≠b ∧ a≠c ∧ b≠c := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> apply h <;> simp [det,turn,mul_comm]

theorem large [Fintype (sites S)] (fin : S.Finite) (dim : full S) :
    3 ≤ Fintype.card (sites S) := by
  classical
  obtain ⟨a,A,b,B,c,C,h⟩ := triple fin dim
  obtain ⟨ab,ac,bc⟩ := distinct h
  let X : sites S := ⟨a,A⟩
  let Y : sites S := ⟨b,B⟩
  let Z : sites S := ⟨c,C⟩
  have p : X≠Y := fun e => ab (congrArg Subtype.val e)
  have q : X≠Z := fun e => ac (congrArg Subtype.val e)
  have r : Y≠Z := fun e => bc (congrArg Subtype.val e)
  simpa [p,q,r] using Finset.card_le_univ ({X,Y,Z} : Finset (sites S))

theorem fullInsert (dim : full S) (p : Plane) : full (insert p S) := by
  obtain ⟨a,A,b,B,c,C,h⟩ := dim
  have l := convexHull_mono (𝕜:=ℝ) (Set.subset_insert p S)
  exact ⟨a,l A,b,l B,c,l C,h⟩

end
end Unordered
