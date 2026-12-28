import ThabitPrefix64Part38447
import ThabitPrefix64Part44639
import ThabitPrefix64Part48451
import ThabitPrefix64Part50959
import ThabitPrefix64Part59044
import ThabitPrefix64Part61600
import ThabitPrefix64Part63700

/-! Combined kernel evaluations for the remaining exponents through 65,536. -/
namespace ThabitPrefix64Remainder
open ThabitNumber (thabitNumber)


/-- Each listed exponent has a composite first member, by an independent kernel evaluation. -/
theorem all_composite {n : ℕ} (hn : n ∈ [33967, 34276, 38447, 40327, 41767, 43055, 44639, 45424, 45784, 47140, 48451, 48751, 48991, 50011, 50959, 51727, 55276, 58591, 59044, 59347, 60400, 60787, 61600, 62207, 63179, 63604, 63700, 65467]) : ¬(thabitNumber (n-1)).Prime := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ThabitPrefix64FirstTwo.at_33967
  · exact ThabitPrefix64FirstTwo.at_34276
  · exact at_38447
  · exact at_40327
  · exact at_41767
  · exact at_43055
  · exact at_44639
  · exact at_45424
  · exact at_45784
  · exact at_47140
  · exact at_48451
  · exact at_48751
  · exact at_48991
  · exact at_50011
  · exact at_50959
  · exact at_51727
  · exact at_55276
  · exact at_58591
  · exact at_59044
  · exact at_59347
  · exact at_60400
  · exact at_60787
  · exact at_61600
  · exact at_62207
  · exact at_63179
  · exact at_63604
  · exact at_63700
  · exact at_65467

#print axioms all_composite
end ThabitPrefix64Remainder
