import DiameterTest

/-! Eleven exact positive pivot tests for the common center obstruction. -/
namespace V13.Diameter
set_option maxHeartbeats 3500000
set_option maxRecDepth 9500

theorem start0 : closes start initial 0 0 :=
  usingPivots [1,1,1,1,1,1,1,1,1,1] (by decide +kernel)
theorem start1 : closes start initial 0 1 :=
  usingPivots [3,1,1,1,1,1,1,1,10,2] (by decide +kernel)
theorem start2 : closes start initial 0 2 :=
  usingPivots [9,17,1,42,63,63,63,30,49,5] (by decide +kernel)
theorem low0 : closes low leanA 1 0 :=
  usingPivots [9628,27890,30504,33904,37013,39812,3523,275,25821,23812,13317,22] (by decide +kernel)
theorem low1 : closes low leanA 1 1 :=
  usingPivots [1169,14310,15479,16832,17810,18532,1808,32,3854,1987,12194,51] (by decide +kernel)
theorem low2 : closes low leanA 1 2 :=
  usingPivots [1394,11173,15821,17471,18888,20091,1828,220,2871,13958,38328,65] (by decide +kernel)
theorem low3 : closes low leanA 1 3 :=
  usingPivots [188,34068,83624,2167,2384,2623,197,1389,116195,165065,233935,337] (by decide +kernel)
theorem lowAll : ∀ j, closes low leanA 1 j := by
  intro j
  fin_cases j
  · exact low0
  · exact low1
  · exact low2
  · exact low3
theorem high0 : closes high leanB 2 0 :=
  usingPivots [172113,387832,565807,551160,612402,706793,55624,1,976232,976090,648945,568] (by decide +kernel)
theorem high1 : closes high leanB 2 1 :=
  usingPivots [42364,478888,358862,126600,162089,262198,17872,36254,962351,626185,585685,3998] (by decide +kernel)
theorem high2 : closes high leanB 2 2 :=
  usingPivots [1584,5418,14831,18262,20042,21325,1900,109,6492,14649,52954,121] (by decide +kernel)
theorem high3 : closes high leanB 2 3 :=
  usingPivots [1754,9132,405637,53218,59451,45211,2541,679,673206,1088219,1758045,4093] (by decide +kernel)
theorem highAll : ∀ j, closes high leanB 2 j := by
  intro j
  fin_cases j
  · exact high0
  · exact high1
  · exact high2
  · exact high3

theorem radiusThree {R A B C : E} (nz : R ≠ 0) (h : canStep R A)
    (e : canStep A B) (f : canStep B C) : ¬offered R A B C := by
  intro offers
  obtain ⟨W,first,hit⟩ := offers (R+A) R (Or.inl rfl)
  rcases first with easy|⟨U,V,g,i,j⟩
  · exact shortImpossible nz (initialSeen h e f) start0 start1 start2 hit easy
  have conditions := armsSeen (chain h e f g i j hit)
  by_cases small : less A B
  · obtain ⟨T,w,t⟩ := offers (dSmall A B) A (Or.inr (Or.inl rfl))
    exact wholeImpossible nz (conditions.1 small) lowAll t w
  obtain ⟨T,w,t⟩ := offers (dLarge R A B C V W) B (Or.inr (Or.inr rfl))
  exact wholeImpossible nz (conditions.2 small) highAll t w

end V13.Diameter
#print V13.Diameter.offered
#print axioms V13.Diameter.radiusThree
