import ChainShape

/-! Exact test with attachment at label 3. Each support query covers
all seven outcomes. Only the integer pivot computations enter the proof. -/
namespace V13.Separation.Spread3
open V13.Gram

def first : Row 7 := ![1,1,0,0,0,0,0]
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def next5 : Row 7 := ![1,1,2,4,0,0,0]

theorem branch0 {X : Fin 7 → E} (h : ChainShape 1000 3 X)
    (hit : fits 1000 X (fromSupport first 0 0)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [13,35,5,5,3,1,1] (by decide +kernel)

theorem branch1 {X : Fin 7 → E} (h : ChainShape 1000 3 X)
    (hit : fits 1000 X (fromSupport first 0 1)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [54,155,5,5,3,1,1] (by decide +kernel)

theorem branch2 {X : Fin 7 → E} (h : ChainShape 1000 3 X)
    (hit : fits 1000 X (fromSupport first 0 2)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [77,133,517,5,3,1,1] (by decide +kernel)

theorem branch3 {X : Fin 7 → E} (h : ChainShape 1000 3 X)
    (hit : fits 1000 X (fromSupport first 0 3)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [95,127,481,775,3,1,1] (by decide +kernel)

theorem branch4 {X : Fin 7 → E} (h : ChainShape 1000 3 X)
    (hit : fits 1000 X (fromSupport first 0 4)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [246,440,885,1532,2497,1,1] (by decide +kernel)

theorem branch5 {X : Fin 7 → E} (h : ChainShape 1000 3 X)
    (hit : fits 1000 X (fromSupport first 0 5)) : False := by
  have base := h.initial hit
  have b0 (test : fits 1000 X (fromSupport next5 1 0)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [27,63,374,1273,1522,621,664,1] (by decide +kernel)
  have b1 (test : fits 1000 X (fromSupport next5 1 1)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [11,91,84,538,755,797,820,1] (by decide +kernel)
  have b2 (test : fits 1000 X (fromSupport next5 1 2)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [61,380,284,1624,2964,3523,3630,5] (by decide +kernel)
  have b3 (test : fits 1000 X (fromSupport next5 1 3)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [22,96,66,316,746,981,1011,1] (by decide +kernel)
  have b4 (test : fits 1000 X (fromSupport next5 1 4)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [32,97,53,250,681,1150,1100,1] (by decide +kernel)
  have b5 (test : fits 1000 X (fromSupport next5 1 5)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [60,92,48,367,714,1458,2144,1] (by decide +kernel)
  have b6 (test : fits 1000 X (fromSupport next5 1 6)) : False :=
    ruleOut h.nz (List.forall_mem_cons.mpr ⟨test,base⟩)
      [1,2,2,10,19,21,23,16] (by decide +kernel)
  obtain ⟨i,hi⟩ := h.direction next5 1
  fin_cases i
  · exact b0 hi
  · exact b1 hi
  · exact b2 hi
  · exact b3 hi
  · exact b4 hi
  · exact b5 hi
  · exact b6 hi

theorem branch6 {X : Fin 7 → E} (h : ChainShape 1000 3 X)
    (hit : fits 1000 X (fromSupport first 0 6)) : False := by
  have base := h.initial hit
  exact ruleOut h.nz base [246,441,886,1534,3,1,2499] (by decide +kernel)

theorem reject (X : Fin 7 → E) (h : ChainShape 1000 3 X) : False := by
  obtain ⟨i,hi⟩ := h.direction first 0
  fin_cases i
  · exact branch0 h hi
  · exact branch1 h hi
  · exact branch2 h hi
  · exact branch3 h hi
  · exact branch4 h hi
  · exact branch5 h hi
  · exact branch6 h hi

end V13.Separation.Spread3
#print axioms V13.Separation.Spread3.reject
