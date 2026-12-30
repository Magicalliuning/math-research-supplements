import ChainShape

/-! Exact test with attachment at label 0. Each support query covers
all seven outcomes. Only the integer pivot computations enter the proof. -/
namespace V13.Separation.Spread0
open V13.Gram

def first : Row 7 := ![1,1,0,0,0,0,0]
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def next5 : Row 7 := ![4,2,2,10,0,-5,0]

theorem branch0 {X : Fin 7 → E} (h : ChainShape 1000 0 X)
    (hit : fits 1000 X (fromSupport first 0 0)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [14,35,4,4,3,1,1] (by decide +kernel)

theorem branch1 {X : Fin 7 → E} (h : ChainShape 1000 0 X)
    (hit : fits 1000 X (fromSupport first 0 1)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [54,157,4,4,3,1,1] (by decide +kernel)

theorem branch2 {X : Fin 7 → E} (h : ChainShape 1000 0 X)
    (hit : fits 1000 X (fromSupport first 0 2)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [78,135,523,3,3,1,1] (by decide +kernel)

theorem branch3 {X : Fin 7 → E} (h : ChainShape 1000 0 X)
    (hit : fits 1000 X (fromSupport first 0 3)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [96,129,487,785,3,1,1] (by decide +kernel)

theorem branch4 {X : Fin 7 → E} (h : ChainShape 1000 0 X)
    (hit : fits 1000 X (fromSupport first 0 4)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [248,445,894,1549,2526,1,1] (by decide +kernel)

theorem branch5 {X : Fin 7 → E} (h : ChainShape 1000 0 X)
    (hit : fits 1000 X (fromSupport first 0 5)) : False := by
  have base := h.initial hit
  have b0 (test : fits 1000 X (fromSupport next5 1 0)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [5,24,113,294,301,16,19,1] (by decide +kernel)
  have b1 (test : fits 1000 X (fromSupport next5 1 1)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [4,95,134,560,741,802,827,1] (by decide +kernel)
  have b2 (test : fits 1000 X (fromSupport next5 1 2)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [6,107,148,608,856,1048,1091,1] (by decide +kernel)
  have b3 (test : fits 1000 X (fromSupport next5 1 3)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [10,131,192,627,1209,1424,1507,1] (by decide +kernel)
  have b4 (test : fits 1000 X (fromSupport next5 1 4)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [19,169,258,799,1452,2485,2139,1] (by decide +kernel)
  have b5 (test : fits 1000 X (fromSupport next5 1 5)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [361,1735,3001,10189,15812,29454,39868,6] (by decide +kernel)
  have b6 (test : fits 1000 X (fromSupport next5 1 6)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [98,634,1889,4433,5663,4633,6369,2221] (by decide +kernel)
  obtain ⟨i,hi⟩ := h.direction next5 1
  fin_cases i
  · exact b0 hi
  · exact b1 hi
  · exact b2 hi
  · exact b3 hi
  · exact b4 hi
  · exact b5 hi
  · exact b6 hi

theorem branch6 {X : Fin 7 → E} (h : ChainShape 1000 0 X)
    (hit : fits 1000 X (fromSupport first 0 6)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [51,45,5,4,3,1,143] (by decide +kernel)

theorem reject (X : Fin 7 → E) (h : ChainShape 1000 0 X) : False := by
  obtain ⟨i,hi⟩ := h.direction first 0
  fin_cases i
  · exact branch0 h hi
  · exact branch1 h hi
  · exact branch2 h hi
  · exact branch3 h hi
  · exact branch4 h hi
  · exact branch5 h hi
  · exact branch6 h hi

end V13.Separation.Spread0
#print axioms V13.Separation.Spread0.reject
