import ChainShape

/-! Exact test with attachment at label 1. Each support query covers
all seven outcomes. Only the integer pivot computations enter the proof. -/
namespace V13.Separation.Spread1
open V13.Gram

def first : Row 7 := ![1,1,0,0,0,0,0]
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def next5 : Row 7 := ![1,1,2,4,0,-1,0]

theorem branch0 {X : Fin 7 → E} (h : ChainShape 1000 1 X)
    (hit : fits 1000 X (fromSupport first 0 0)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [13,35,4,4,3,1,1] (by decide +kernel)

theorem branch1 {X : Fin 7 → E} (h : ChainShape 1000 1 X)
    (hit : fits 1000 X (fromSupport first 0 1)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [54,155,4,4,3,1,1] (by decide +kernel)

theorem branch2 {X : Fin 7 → E} (h : ChainShape 1000 1 X)
    (hit : fits 1000 X (fromSupport first 0 2)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [77,133,516,3,3,1,1] (by decide +kernel)

theorem branch3 {X : Fin 7 → E} (h : ChainShape 1000 1 X)
    (hit : fits 1000 X (fromSupport first 0 3)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [95,127,479,776,3,1,1] (by decide +kernel)

theorem branch4 {X : Fin 7 → E} (h : ChainShape 1000 1 X)
    (hit : fits 1000 X (fromSupport first 0 4)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [247,443,889,1540,2514,1,1] (by decide +kernel)

theorem branch5 {X : Fin 7 → E} (h : ChainShape 1000 1 X)
    (hit : fits 1000 X (fromSupport first 0 5)) : False := by
  have base := h.initial hit
  have b0 (test : fits 1000 X (fromSupport next5 1 0)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [25,29,283,1074,987,56,62,1] (by decide +kernel)
  have b1 (test : fits 1000 X (fromSupport next5 1 1)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [10,93,94,545,741,792,816,1] (by decide +kernel)
  have b2 (test : fits 1000 X (fromSupport next5 1 2)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [14,96,85,453,759,902,931,1] (by decide +kernel)
  have b3 (test : fits 1000 X (fromSupport next5 1 3)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [20,99,83,373,822,1034,1067,1] (by decide +kernel)
  have b4 (test : fits 1000 X (fromSupport next5 1 4)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [31,102,74,326,778,1307,1204,1] (by decide +kernel)
  have b5 (test : fits 1000 X (fromSupport next5 1 5)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [66,104,62,446,836,1720,2454,1] (by decide +kernel)
  have b6 (test : fits 1000 X (fromSupport next5 1 6)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [135,358,412,2032,3125,3225,3584,1474] (by decide +kernel)
  obtain ⟨i,hi⟩ := h.direction next5 1
  fin_cases i
  · exact b0 hi
  · exact b1 hi
  · exact b2 hi
  · exact b3 hi
  · exact b4 hi
  · exact b5 hi
  · exact b6 hi

theorem branch6 {X : Fin 7 → E} (h : ChainShape 1000 1 X)
    (hit : fits 1000 X (fromSupport first 0 6)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [77,133,4,3,3,1,513] (by decide +kernel)

theorem reject (X : Fin 7 → E) (h : ChainShape 1000 1 X) : False := by
  obtain ⟨i,hi⟩ := h.direction first 0
  fin_cases i
  · exact branch0 h hi
  · exact branch1 h hi
  · exact branch2 h hi
  · exact branch3 h hi
  · exact branch4 h hi
  · exact branch5 h hi
  · exact branch6 h hi

end V13.Separation.Spread1
#print axioms V13.Separation.Spread1.reject
