import ThabitCheckpoint184338Part00
import ThabitCheckpoint184338Part01
import ThabitCheckpoint184338Part02
import ThabitCheckpoint184338Part03
import ThabitCheckpoint184338Part04
import ThabitCheckpoint184338Part05
import ThabitCheckpoint184338Part06
import ThabitCheckpoint184338Part07
import ThabitCheckpoint184338Part08
import ThabitCheckpoint184338Part09
import ThabitCheckpoint184338Part10
import ThabitCheckpoint184338Part11

/-! Join separately verified segments of the Fermat calculation. -/
namespace ThabitCheckpoint184338
open ThabitFermatCheckpoint
set_option exponentiation.threshold 400000
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem first_composite : ¬ (ThabitNumber.thabitNumber 184338).Prime := by
  have h0 := start 184338
  have h1 := ThabitCheckpoint184338Part00.advance_chain h0
  have h2 := ThabitCheckpoint184338Part01.advance_chain h1
  have h3 := ThabitCheckpoint184338Part02.advance_chain h2
  have h4 := ThabitCheckpoint184338Part03.advance_chain h3
  have h5 := ThabitCheckpoint184338Part04.advance_chain h4
  have h6 := ThabitCheckpoint184338Part05.advance_chain h5
  have h7 := ThabitCheckpoint184338Part06.advance_chain h6
  have h8 := ThabitCheckpoint184338Part07.advance_chain h7
  have h9 := ThabitCheckpoint184338Part08.advance_chain h8
  have h10 := ThabitCheckpoint184338Part09.advance_chain h9
  have h11 := ThabitCheckpoint184338Part10.advance_chain h10
  have h12 := ThabitCheckpoint184338Part11.advance_chain h11
  exact composite h12 (by decide +kernel)

#print axioms first_composite
end ThabitCheckpoint184338
