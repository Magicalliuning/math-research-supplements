import ChainShape

/-! Exact test with attachment at label 5. Each support query covers
all seven outcomes. Only the integer pivot computations enter the proof. -/
namespace V13.Separation.Spread5
open V13.Gram

def first : Row 7 := ![1,1,0,0,0,0,0]
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def next5 : Row 7 := ![8,0,4,4,25,0,0]
def next6 : Row 7 := ![3,1,2,3,10,0,0]

theorem branch0 {X : Fin 7 → E} (h : ChainShape 1000 5 X)
    (hit : fits 1000 X (fromSupport first 0 0)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [13,35,5,5,4,3,1] (by decide +kernel)

theorem branch1 {X : Fin 7 → E} (h : ChainShape 1000 5 X)
    (hit : fits 1000 X (fromSupport first 0 1)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [54,155,5,5,4,3,1] (by decide +kernel)

theorem branch2 {X : Fin 7 → E} (h : ChainShape 1000 5 X)
    (hit : fits 1000 X (fromSupport first 0 2)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [77,133,517,5,4,3,1] (by decide +kernel)

theorem branch3 {X : Fin 7 → E} (h : ChainShape 1000 5 X)
    (hit : fits 1000 X (fromSupport first 0 3)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [95,127,481,775,4,3,1] (by decide +kernel)

theorem branch4 {X : Fin 7 → E} (h : ChainShape 1000 5 X)
    (hit : fits 1000 X (fromSupport first 0 4)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [245,439,884,1530,2496,3,1] (by decide +kernel)

theorem branch5 {X : Fin 7 → E} (h : ChainShape 1000 5 X)
    (hit : fits 1000 X (fromSupport first 0 5)) : False := by
  have base := h.initial hit
  have b0 (test : fits 1000 X (fromSupport next5 2 0)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [221,1543,12851,25725,44095,55852,20046,6] (by decide +kernel)
  have b1 (test : fits 1000 X (fromSupport next5 2 1)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [5,90,192,528,1097,1517,1130,1] (by decide +kernel)
  have b2 (test : fits 1000 X (fromSupport next5 2 2)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [5,120,164,390,904,1336,1491,1] (by decide +kernel)
  have b3 (test : fits 1000 X (fromSupport next5 2 3)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [6,136,151,321,786,1263,1722,1] (by decide +kernel)
  have b4 (test : fits 1000 X (fromSupport next5 2 4)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [10,155,144,262,677,1223,2022,1] (by decide +kernel)
  have b5 (test : fits 1000 X (fromSupport next5 2 5)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [14,169,126,186,565,1111,2244,1] (by decide +kernel)
  have b6 (test : fits 1000 X (fromSupport next5 2 6)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [7,38,46,83,272,409,771,578] (by decide +kernel)
  obtain ⟨i,hi⟩ := h.direction next5 2
  fin_cases i
  · exact b0 hi
  · exact b1 hi
  · exact b2 hi
  · exact b3 hi
  · exact b4 hi
  · exact b5 hi
  · exact b6 hi

theorem branch6 {X : Fin 7 → E} (h : ChainShape 1000 5 X)
    (hit : fits 1000 X (fromSupport first 0 6)) : False := by
  have base := h.initial hit
  have b0 (test : fits 1000 X (fromSupport next6 2 0)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [446,1304,12046,26631,43891,48512,16179,17201] (by decide +kernel)
  have b1 (test : fits 1000 X (fromSupport next6 2 1)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [1,9,13,47,98,122,97,98] (by decide +kernel)
  have b2 (test : fits 1000 X (fromSupport next6 2 2)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [1,10,10,30,78,109,124,125] (by decide +kernel)
  have b3 (test : fits 1000 X (fromSupport next6 2 3)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [3,23,18,44,134,212,290,292] (by decide +kernel)
  have b4 (test : fits 1000 X (fromSupport next6 2 4)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [4,25,18,34,114,223,343,345] (by decide +kernel)
  have b5 (test : fits 1000 X (fromSupport next6 2 5)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [3,13,8,11,48,104,198,190] (by decide +kernel)
  have b6 (test : fits 1000 X (fromSupport next6 2 6)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [42,147,85,67,601,1050,2359,3154] (by decide +kernel)
  obtain ⟨i,hi⟩ := h.direction next6 2
  fin_cases i
  · exact b0 hi
  · exact b1 hi
  · exact b2 hi
  · exact b3 hi
  · exact b4 hi
  · exact b5 hi
  · exact b6 hi

theorem reject (X : Fin 7 → E) (h : ChainShape 1000 5 X) : False := by
  obtain ⟨i,hi⟩ := h.direction first 0
  fin_cases i
  · exact branch0 h hi
  · exact branch1 h hi
  · exact branch2 h hi
  · exact branch3 h hi
  · exact branch4 h hi
  · exact branch5 h hi
  · exact branch6 h hi

end V13.Separation.Spread5
#print axioms V13.Separation.Spread5.reject
