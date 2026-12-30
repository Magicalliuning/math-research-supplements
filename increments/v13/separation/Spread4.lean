import ChainShape

/-! Exact test with attachment at label 4. Each support query covers
all seven outcomes. Only the integer pivot computations enter the proof. -/
namespace V13.Separation.Spread4
open V13.Gram

def first : Row 7 := ![1,1,0,0,0,0,0]
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def next5 : Row 7 := ![1,0,3,4,0,0,0]
def next6 : Row 7 := ![1,0,3,4,0,0,0]

theorem branch0 {X : Fin 7 → E} (h : ChainShape 1000 4 X)
    (hit : fits 1000 X (fromSupport first 0 0)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [13,35,5,5,4,1,1] (by decide +kernel)

theorem branch1 {X : Fin 7 → E} (h : ChainShape 1000 4 X)
    (hit : fits 1000 X (fromSupport first 0 1)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [54,155,5,5,4,1,1] (by decide +kernel)

theorem branch2 {X : Fin 7 → E} (h : ChainShape 1000 4 X)
    (hit : fits 1000 X (fromSupport first 0 2)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [77,133,517,5,4,1,1] (by decide +kernel)

theorem branch3 {X : Fin 7 → E} (h : ChainShape 1000 4 X)
    (hit : fits 1000 X (fromSupport first 0 3)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [95,127,481,775,4,1,1] (by decide +kernel)

theorem branch4 {X : Fin 7 → E} (h : ChainShape 1000 4 X)
    (hit : fits 1000 X (fromSupport first 0 4)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [245,439,884,1530,2496,1,1] (by decide +kernel)

theorem branch5 {X : Fin 7 → E} (h : ChainShape 1000 4 X)
    (hit : fits 1000 X (fromSupport first 0 5)) : False := by
  have base := h.initial hit
  have b0 (test : fits 1000 X (fromSupport next5 1 0)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [35,198,683,1853,2676,2137,2430,1] (by decide +kernel)
  have b1 (test : fits 1000 X (fromSupport next5 1 1)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [13,86,86,502,862,835,858,1] (by decide +kernel)
  have b2 (test : fits 1000 X (fromSupport next5 1 2)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [65,371,285,1343,3109,3663,3774,5] (by decide +kernel)
  have b3 (test : fits 1000 X (fromSupport next5 1 3)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [22,95,63,256,696,981,1010,1] (by decide +kernel)
  have b4 (test : fits 1000 X (fromSupport next5 1 4)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [30,95,48,172,618,983,1057,1] (by decide +kernel)
  have b5 (test : fits 1000 X (fromSupport next5 1 5)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [46,90,62,321,647,1274,1944,1] (by decide +kernel)
  have b6 (test : fits 1000 X (fromSupport next5 1 6)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [97,98,105,709,1336,2145,1359,2337] (by decide +kernel)
  obtain ⟨i,hi⟩ := h.direction next5 1
  fin_cases i
  · exact b0 hi
  · exact b1 hi
  · exact b2 hi
  · exact b3 hi
  · exact b4 hi
  · exact b5 hi
  · exact b6 hi

theorem branch6 {X : Fin 7 → E} (h : ChainShape 1000 4 X)
    (hit : fits 1000 X (fromSupport first 0 6)) : False := by
  have base := h.initial hit
  have b0 (test : fits 1000 X (fromSupport next6 1 0)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [35,198,683,1853,2676,2137,1,2430] (by decide +kernel)
  have b1 (test : fits 1000 X (fromSupport next6 1 1)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [13,86,86,502,862,835,1,858] (by decide +kernel)
  have b2 (test : fits 1000 X (fromSupport next6 1 2)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [65,371,285,1343,3109,3663,5,3774] (by decide +kernel)
  have b3 (test : fits 1000 X (fromSupport next6 1 3)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [22,95,63,256,696,981,1,1010] (by decide +kernel)
  have b4 (test : fits 1000 X (fromSupport next6 1 4)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [30,95,48,172,618,983,1,1057] (by decide +kernel)
  have b5 (test : fits 1000 X (fromSupport next6 1 5)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [97,98,105,709,1336,2145,2337,1359] (by decide +kernel)
  have b6 (test : fits 1000 X (fromSupport next6 1 6)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [46,90,62,321,647,1274,1,1944] (by decide +kernel)
  obtain ⟨i,hi⟩ := h.direction next6 1
  fin_cases i
  · exact b0 hi
  · exact b1 hi
  · exact b2 hi
  · exact b3 hi
  · exact b4 hi
  · exact b5 hi
  · exact b6 hi

theorem reject (X : Fin 7 → E) (h : ChainShape 1000 4 X) : False := by
  obtain ⟨i,hi⟩ := h.direction first 0
  fin_cases i
  · exact branch0 h hi
  · exact branch1 h hi
  · exact branch2 h hi
  · exact branch3 h hi
  · exact branch4 h hi
  · exact branch5 h hi
  · exact branch6 h hi

end V13.Separation.Spread4
#print axioms V13.Separation.Spread4.reject
