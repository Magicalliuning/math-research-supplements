import Hard00
import Hard01
import Hard02
import Hard03
import Hard04
import Hard05
import Hard06
import Hard07
import Hard08
import Hard09
import Hard10
import Hard11
import Hard12
import Hard13
import Hard14
import Hard15
import Hard16
import Hard17
import Hard18
import Hard19
import Hard20

import SortedSets

namespace V13.Hard
open V13.Gram
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem no114 : rejected 0 arrows := by
  refine special 0 2 3 arrows d0 d1 d2 t H0 H1 H2 H3 T (by decide) vSum ?_ ?_ ?_ ?_
  · intro i mem
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with a|a|a|a <;> subst i
    · exact vs3_0
    · exact vs3_6
    · exact vs3_7
    · exact vs3_8
  · intro i mem
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with a|a|a|a <;> subst i
    · exact vs2_0
    · exact vs2_6
    · exact vs2_7
    · exact vs2_8
  · exact Table.cover0 (fun s => positiveGiven 0 arrows (corrected d0 t H0 T d2 3 H3 s))
      v0_00 v0_01 v0_02 v0_03 v0_04 v0_05 v0_06
      v0_07 v0_08 v0_09 v0_10 v0_11 v0_12 v0_13
      v0_14 v0_15 v0_16 v0_17 v0_18 v0_19 v0_20
      v0_21 v0_22 v0_23 v0_24 v0_25 v0_26 v0_27
      v0_28 v0_29 v0_30 v0_31 v0_32 v0_33 v0_34
      v0_35 v0_36 v0_37 v0_38 v0_39 v0_40 v0_41
      v0_42 v0_43 v0_44 v0_45 v0_46 v0_47 v0_48
      v0_49 v0_50 v0_51 v0_52 v0_53 v0_54 v0_55
  · exact Table.cover2 (fun s => positiveGiven 0 arrows (baseTest d1 (-t) H1 s))
      v1_00 v1_01 v1_02 v1_03 v1_04 v1_05 v1_06
      v1_07 v1_08 v1_09 v1_10 v1_11 v1_12 v1_13
      v1_14 v1_15 v1_16 v1_17 v1_18 v1_19 v1_20
      v1_21 v1_22 v1_23 v1_24 v1_25 v1_26 v1_27
      v1_28 v1_29 v1_30 v1_31 v1_32 v1_33 v1_34
      v1_35 v1_36 v1_37 v1_38 v1_39 v1_40 v1_41
      v1_42 v1_43 v1_44 v1_45 v1_46 v1_47 v1_48
      v1_49 v1_50 v1_51 v1_52 v1_53 v1_54 v1_55

/-- The root splits into arms of lengths one and seven. Labels need
not describe edges of a specific polytope graph. -/
theorem shortLong (v : Fin 9 → E) (h : Body (hull v)) (nz : v 0 ≠ centroid (hull v))
    (x1 : edge v 0 1) (x2 : edge v 0 2) (x3 : edge v 2 3)
    (x4 : edge v 3 4) (x5 : edge v 4 5) (x6 : edge v 5 6)
    (x7 : edge v 6 7) (x8 : edge v 7 8) : False := by
  have test (i j : Fin 9) (step : edge v i j) :
      signed (Partition.centerLabel v) (one j,one j - one i) := by
    simp only [signed,lin_one,lin_sub,inner_sub_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm,sub_nonpos]
    exact step
  refine no114 v h (sub_ne_zero.mpr nz) ?_
  simp only [arrows,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨test _ _ x1,test _ _ x2,test _ _ x3,test _ _ x4,test _ _ x5,
    test _ _ x6,test _ _ x7,test _ _ x8⟩

end V13.Hard
