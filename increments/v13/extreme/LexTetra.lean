import ExchangeFrame
import Mathlib.Data.Finset.Sort

/-! A nonrecursive tetrahedron weight for a full-dimensional finite hull.
The anchor must be at the origin. Every other input label may be
redundant and the labels need not have distinct positions. -/
open Set MeasureTheory V13.Tet
noncomputable section
namespace V13.Partition

theorem massByDelta (a b c : E) : mass (cell a b c) = |delta a b c| * mass ref := by
  have e : cell a b c = (lin a b c).toLinearMap '' ref := by
    change cell a b c = (fun x => lin a b c x) '' ref
    simpa only [zero_add] using (imageZero a b c).symm
  rw [e,mass,Measure.real,Measure.addHaar_image_linearMap,
    show (lin a b c).toLinearMap.det = delta a b c from Tet.det a b c,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem momentByDelta (a b c : E) (h : delta a b c ≠ 0) :
    (∫ x in cell a b c, x) = (mass ref/4) • (|delta a b c| • (a+b+c)) := by
  have eq := integralChange 0 a b c h (fun x => x)
  have ii : Integrable (fun x : E => x) (volume.restrict ref) :=
    continuous_id.continuousOn.integrableOn_compact (compact X Y Z)
  rw [imageZero] at eq
  simp only [zero_add] at eq
  rw [eq,(lin a b c).integral_comp_comm ii,refMoment,map_smul,smul_comm,
    eval a b c (X+Y+Z)]
  simp [X,Y,Z,pt,add_assoc,delta]

variable {ι : Type} [LinearOrder ι] {r : ι} {v : ι → E}
abbrev BaseFour (r : ι) := {s : Finset ι // r ∈ s ∧ s.card = 4}

def leg (t : BaseFour r) := (t.val.erase r).orderEmbOfFin
  (show (t.val.erase r).card = 3 by rw [Finset.card_erase_of_mem t.property.1,t.property.2])

theorem legSet (t : BaseFour r) : t.val = {r,leg t 0,leg t 1,leg t 2} := by
  have sub : range (leg t) = ↑(t.val.erase r) := Finset.range_orderEmbOfFin _ _
  have e : t.val.erase r = {leg t 0,leg t 1,leg t 2} := by
    ext x
    change x ∈ (↑(t.val.erase r):Set ι) ↔ _
    rw [← sub]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact mem_range_self _
    · exact mem_range_self _
    exact mem_range_self _
  rw [← e,Finset.insert_erase t.property.1]

def signedWeight (v : ι → E) (t : BaseFour r) :=
  delta (v (leg t 0)) (v (leg t 1)) (v (leg t 2))

def cornerSum (v : ι → E) (t : BaseFour r) :=
  v (leg t 0) + v (leg t 1) + v (leg t 2)

theorem legCell (t : BaseFour r) (o : v r = 0) :
    region v t.val = cell (v (leg t 0)) (v (leg t 1)) (v (leg t 2)) := by
  unfold region
  rw [legSet]
  simp [cell,Set.image_insert_eq,o]

variable [Fintype ι]

def selectedFour (v : ι → E) (t : BaseFour r) :=
  signedWeight v t ≠ 0 ∧ ∀ i, noGain (r::Finset.univ.sort (· ≤ ·))
    (spike i - bary v r (leg t 0) (leg t 1) (leg t 2) i)

def listed (v : ι → E) (t : BaseFour r) :=
  active v (r::Finset.univ.sort (· ≤ ·)) t.val

theorem positiveCell (t : BaseFour r) (o : v r = 0) (h : listed v t) :
    signedWeight v t ≠ 0 := by
  have full := (spanFull (independent (by simp) h)).mpr t.property.2
  have bd : Body (region v t.val) := ⟨regionCompact v _,convex_convexHull _ _,full⟩
  have pos := bd.pos
  rw [legCell _ o,massByDelta] at pos
  intro z
  unfold signedWeight at z
  rw [z,abs_zero,zero_mul] at pos
  exact lt_irrefl _ pos

theorem select_iff (t : BaseFour r) (o : v r = 0) :
    selectedFour v t ↔ listed v t := by
  have cells (nz : signedWeight v t ≠ 0) :
      listed v t ↔ ∀ i, noGain (r::Finset.univ.sort (· ≤ ·))
        (spike i - bary v r (leg t 0) (leg t 1) (leg t 2) i) := by
    unfold listed
    rw [legSet]
    exact exchangeTest _ o nz
  constructor
  · rintro ⟨nz,all⟩
    exact (cells nz).mpr all
  intro h
  have nz := positiveCell t o h
  exact ⟨nz,(cells nz).mp h⟩

abbrev Sel (v : ι → E) (r : ι) := {t : BaseFour r // selectedFour v t}

end V13.Partition
#print axioms V13.Partition.massByDelta
#print axioms V13.Partition.momentByDelta
#print axioms V13.Partition.select_iff
