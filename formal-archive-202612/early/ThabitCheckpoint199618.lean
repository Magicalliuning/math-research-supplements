import ThabitCheckpoint199618Part00
import ThabitCheckpoint199618Part01
import ThabitCheckpoint199618Part02
import ThabitCheckpoint199618Part03
import ThabitCheckpoint199618Part04
import ThabitCheckpoint199618Part05
import ThabitCheckpoint199618Part06
import ThabitCheckpoint199618Part07
import ThabitCheckpoint199618Part08
import ThabitCheckpoint199618Part09
import ThabitCheckpoint199618Part10
import ThabitCheckpoint199618Part11
import ThabitCheckpoint199618Part12

/-! Join separately verified segments of the Fermat calculation. -/
namespace ThabitCheckpoint199618
open ThabitFermatCheckpoint
set_option exponentiation.threshold 400000
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem first_composite : ¬ (ThabitNumber.thabitNumber 199618).Prime := by
  have h0 := start 199618
  have h1 := ThabitCheckpoint199618Part00.advance_chain h0
  have h2 := ThabitCheckpoint199618Part01.advance_chain h1
  have h3 := ThabitCheckpoint199618Part02.advance_chain h2
  have h4 := ThabitCheckpoint199618Part03.advance_chain h3
  have h5 := ThabitCheckpoint199618Part04.advance_chain h4
  have h6 := ThabitCheckpoint199618Part05.advance_chain h5
  have h7 := ThabitCheckpoint199618Part06.advance_chain h6
  have h8 := ThabitCheckpoint199618Part07.advance_chain h7
  have h9 := ThabitCheckpoint199618Part08.advance_chain h8
  have h10 := ThabitCheckpoint199618Part09.advance_chain h9
  have h11 := ThabitCheckpoint199618Part10.advance_chain h10
  have h12 := ThabitCheckpoint199618Part11.advance_chain h11
  have h13 := ThabitCheckpoint199618Part12.advance_chain h12
  exact composite h13 (by decide +kernel)

#print axioms first_composite
end ThabitCheckpoint199618
