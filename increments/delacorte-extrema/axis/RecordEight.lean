import Chain58

/- The lower witness in A261177.R1, reflected across the opposite diagonal
   and with printed 32 and 64 exchanged. The score and every pin are
   rechecked here, independently of the lower-bound proof.
   Contest and upstream board credit as in the accompanying README. -/
namespace DelacorteRadialBound.Eight
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private def byLabel : Array (Fin 64) := #[44, 37, 18, 38, 43, 24, 25, 53, 13, 4, 45, 23, 21, 9, 14, 49, 34, 47, 42, 58, 32, 39, 29, 57, 22, 59, 54, 55, 52, 63, 51, 2, 50, 46, 60, 56, 19, 17, 41, 15, 27, 62, 35, 16, 48, 33, 28, 7, 30, 40, 10, 5, 26, 1, 3, 8, 31, 11, 20, 0, 36, 12, 6, 61]
private def bySeat : Array (Fin 64) := #[59, 53, 31, 54, 9, 51, 62, 47, 55, 13, 50, 57, 61, 8, 14, 39, 43, 37, 2, 36, 58, 12, 24, 11, 5, 6, 52, 40, 46, 22, 48, 56, 20, 45, 16, 42, 60, 1, 3, 21, 49, 38, 18, 4, 0, 10, 33, 17, 44, 15, 32, 30, 28, 7, 26, 27, 35, 23, 19, 25, 34, 63, 41, 29]
private def seatOf (i : Fin 64) := byLabel[i.val]?.getD 0
private def tileAt (j : Fin 64) := bySeat[j.val]?.getD 0

def record : Layout :=
  ⟨seatOf, tileAt, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩

theorem attained_frame : frame58 record := by
  unfold frame58
  decide +kernel

theorem attained_value : GridR1.score (physical record) = 137617 := by decide +kernel

theorem record_site : OMA.S_oeis_a261177.val 8
    (fun s => ((physical record).symm s).val+1) = 137617 := by
  change siteScore (physical record) = _
  rw [unordered,attained_value];rfl

theorem record_objective : objective record = 550468 := by
  rw [score_eq,attained_value];rfl

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.record_site
#print axioms DelacorteRadialBound.Eight.attained_frame
#print axioms DelacorteRadialBound.Eight.record_site
#print axioms DelacorteRadialBound.Eight.record_objective
