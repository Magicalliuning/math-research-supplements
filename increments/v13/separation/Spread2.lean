import ChainShape

/-! Exact test with attachment at label 2. Each support query covers
all seven outcomes. Only the integer pivot computations enter the proof. -/
namespace V13.Separation.Spread2
open V13.Gram

def first : Row 7 := ![1,1,0,0,0,0,0]
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def next5 : Row 7 := ![1,0,1,4,0,0,0]

theorem branch0 {X : Fin 7 → E} (h : ChainShape 1000 2 X)
    (hit : fits 1000 X (fromSupport first 0 0)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [13,35,5,4,3,1,1] (by decide +kernel)

theorem branch1 {X : Fin 7 → E} (h : ChainShape 1000 2 X)
    (hit : fits 1000 X (fromSupport first 0 1)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [54,155,5,4,3,1,1] (by decide +kernel)

theorem branch2 {X : Fin 7 → E} (h : ChainShape 1000 2 X)
    (hit : fits 1000 X (fromSupport first 0 2)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [77,133,517,3,3,1,1] (by decide +kernel)

theorem branch3 {X : Fin 7 → E} (h : ChainShape 1000 2 X)
    (hit : fits 1000 X (fromSupport first 0 3)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [95,127,480,775,3,1,1] (by decide +kernel)

theorem branch4 {X : Fin 7 → E} (h : ChainShape 1000 2 X)
    (hit : fits 1000 X (fromSupport first 0 4)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [246,441,886,1534,2503,1,1] (by decide +kernel)

theorem branch5 {X : Fin 7 → E} (h : ChainShape 1000 2 X)
    (hit : fits 1000 X (fromSupport first 0 5)) : False := by
  have base := h.initial hit
  have b0 (test : fits 1000 X (fromSupport next5 1 0)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [68,98,636,1774,2931,1100,1218,1] (by decide +kernel)
  have b1 (test : fits 1000 X (fromSupport next5 1 1)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [19,85,113,491,942,853,878,1] (by decide +kernel)
  have b2 (test : fits 1000 X (fromSupport next5 1 2)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [23,97,99,373,821,1004,1037,1] (by decide +kernel)
  have b3 (test : fits 1000 X (fromSupport next5 1 3)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [32,103,94,313,754,1111,1151,1] (by decide +kernel)
  have b4 (test : fits 1000 X (fromSupport next5 1 4)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [44,108,82,257,658,1190,1231,1] (by decide +kernel)
  have b5 (test : fits 1000 X (fromSupport next5 1 5)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [66,105,88,338,653,1339,1967,1] (by decide +kernel)
  have b6 (test : fits 1000 X (fromSupport next5 1 6)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [1,2,3,10,18,20,22,9] (by decide +kernel)
  obtain ⟨i,hi⟩ := h.direction next5 1
  fin_cases i
  · exact b0 hi
  · exact b1 hi
  · exact b2 hi
  · exact b3 hi
  · exact b4 hi
  · exact b5 hi
  · exact b6 hi

theorem branch6 {X : Fin 7 → E} (h : ChainShape 1000 2 X)
    (hit : fits 1000 X (fromSupport first 0 6)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [95,127,480,4,3,1,773] (by decide +kernel)

theorem reject (X : Fin 7 → E) (h : ChainShape 1000 2 X) : False := by
  obtain ⟨i,hi⟩ := h.direction first 0
  fin_cases i
  · exact branch0 h hi
  · exact branch1 h hi
  · exact branch2 h hi
  · exact branch3 h hi
  · exact branch4 h hi
  · exact branch5 h hi
  · exact branch6 h hi

end V13.Separation.Spread2
#print axioms V13.Separation.Spread2.reject
