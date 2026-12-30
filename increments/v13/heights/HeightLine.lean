import HeightProof
import ProfileTree

/-! Exclude a centroid rectangle with an oblique stress inequality. -/
open V13.Orbit V13.Screen V13.Screen.Profile V13.ShortFan
namespace V13.Barrier

variable {ι : Type}

def turnP (P : ι → IP) (d : IP) (i : ι) :=
  (evalI d (P i),if d.1=0 then (P i).1 else (P i).2)

variable [LinearOrder ι] [Fintype ι]

def verifiedPrice (P U : ι → IP) (r : ι) (d : IP) (q : ℤ) :=
  let Y := turnP P d
  independentI (shiftI Y r) && pairI (shiftI Y r) U (q-(Y r).1)

noncomputable section
variable {v : ι → E} {a b : E} {P U : ι → IP} {r : ι} {d : IP} {q : ℤ}

theorem lower (h : View P v a b) (good : verifiedPrice P U r d q = true) :
    (q:ℝ) ≤ level d (inner ℝ a (centroid (hull v))) (inner ℝ b (centroid (hull v))) := by
  rw [verifiedPrice,Bool.and_eq_true] at good
  let x : Form := (d.1:ℝ) • readout a + (d.2:ℝ) • readout b
  let y : Form := if d.1=0 then readout a else readout b
  have px (i) : x (v i)=(turnP P d i).1 := by
    simp [x,turnP,evalI,readout,h.first,h.second]
  have py (i) : y (v i)=(turnP P d i).2 := by
    unfold y turnP
    split <;> simp [readout,h.first,h.second]
  exact checkedLower h.body px py good.1 good.2

theorem discard {T : Rect} (good : verifiedPrice P U r d q = true)
    (cut : supportI T d < q) : impossible P T := by
  intro v a b c root p h mem _ _ _
  have bad := (lower h good).trans (cap d mem)
  exact cut.not_ge (by exact_mod_cast bad)

end
end V13.Barrier
#print axioms V13.Barrier.lower
#print axioms V13.Barrier.discard
