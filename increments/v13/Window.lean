import Tube

namespace V13.Tube
open Gram
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def sample : Data :=
  ![![100000,0,0], ![62547,48775,0], ![32860,64241,6858], ![4119,66243,1416],
    ![-20484,57718,29329], ![-38191,41770,-32139], ![-47465,22950,50000],
    ![-47465,-22950,-50000], ![-38191,-41770,32139], ![-20484,-57718,-29329],
    ![4119,-66243,-1416], ![32860,-64241,-6858], ![62547,-48775,0]]

def left : List Arc := [(6,7,20176),(7,8,26065),(8,9,17489),(10,11,31788),(12,0,4482)]
def right : List Arc := [(1,0,4482),(3,2,31788),(5,4,17489),(6,5,26065),(7,6,20176)]
def mid : List Arc := [(1,0,9683),(4,3,24257),(5,4,16060),(8,9,16060),
  (9,10,24257),(12,0,9683)]

/-- The cut after k gives arms 1,...,k and 12,11,...,k+1 from root zero. -/
def parent (k i : Labels) : Labels :=
  if i.val ≤ k.val then ⟨i.val-1,by omega⟩ else i+1

def uses (p : Labels → Labels) (l : List Arc) := ∀ e ∈ l, e.1 ≠ 0 ∧ p e.1 = e.2.1

def radius (k : Labels) : ℕ := if k = 6 then 29 else 290

def choose (k : Labels) : List Arc := if k < 6 then left else if k = 6 then mid else right

theorem smallAll : ∀ k, ∀ e ∈ choose k, small sample e := by
  intro k
  unfold choose
  split
  · decide +kernel
  split <;> decide +kernel

theorem checks : ∀ k, validMatrix (matrix sample (radius k) (choose k)) = true := by
  intro k
  by_cases h : k = 6
  · subst k;decide +kernel
  rw [radius,if_neg h,choose,if_neg h]
  split <;> decide +kernel

theorem covers : ∀ k, uses (parent k) (choose k) := by
  unfold uses
  decide +kernel

theorem skip {v : Labels → E} {X : Fin 3 → E} (nz : ∃ i, X i ≠ 0)
    (k : Labels) (near : fits v sample X (radius k)) :
    ¬∀ e ∈ choose k, blocked (centroid (hull v)) (v e.1) (v e.2.1) :=
  impossible near nz _ (smallAll k) (checks k)

theorem excludes {v : Labels → E} {X : Fin 3 → E} (s : Shape v)
    (nz : ∃ i, X i ≠ 0) (k : Labels) (near : fits v sample X (radius k))
    (p : Labels → Labels) (sub : uses p (choose k)) : ¬works v 0 p := by
  intro w
  apply skip nz k near
  intro e he
  obtain ⟨n,eq⟩ := sub e he
  rw [← eq]
  exact (arrow_iff s _ _).mp (w e.1 n).2

theorem allCuts {v : Labels → E} {X : Fin 3 → E} (s : Shape v)
    (nz : ∃ i, X i ≠ 0) (k : Labels) (near : fits v sample X (radius k)) :
    ¬works v 0 (parent k) := excludes s nz k near _ (covers k)

theorem sevenCuts {v : Labels → E} {X : Fin 3 → E} (s : Shape v)
    (nz : ∃ i, X i ≠ 0) (near : fits v sample X 29) (k : Fin 7) :
    ¬works v 0 (parent ⟨k.val,by omega⟩) := by
  apply allCuts s nz
  intro i
  apply (near i).trans
  apply mul_le_mul_of_nonneg_right _ (sizeNN _)
  unfold radius
  split <;> norm_num

end V13.Tube

#check V13.Tube.excludes
#check V13.Tube.allCuts
#print V13.Tube.fits
#print V13.Tube.parent
#print axioms V13.Tube.error
#print axioms V13.Tube.impossible
#print axioms V13.Tube.checks
#print axioms V13.Tube.excludes
#print axioms V13.Tube.allCuts
#print axioms V13.Tube.sevenCuts
