import ThabitCheckpoint195903Part00
import ThabitCheckpoint195903Part01
import ThabitCheckpoint195903Part02
import ThabitCheckpoint195903Part03
import ThabitCheckpoint195903Part04
import ThabitCheckpoint195903Part05
import ThabitCheckpoint195903Part06
import ThabitCheckpoint195903Part07
import ThabitCheckpoint195903Part08
import ThabitCheckpoint195903Part09
import ThabitCheckpoint195903Part10
import ThabitCheckpoint195903Part11

/-! Join separately verified segments of the Fermat calculation. -/
namespace ThabitCheckpoint195903
open ThabitFermatCheckpoint
set_option exponentiation.threshold 400000
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem first_composite : ¬ (ThabitNumber.thabitNumber 195903).Prime := by
  have h0 := start 195903
  have h1 := ThabitCheckpoint195903Part00.advance_chain h0
  have h2 := ThabitCheckpoint195903Part01.advance_chain h1
  have h3 := ThabitCheckpoint195903Part02.advance_chain h2
  have h4 := ThabitCheckpoint195903Part03.advance_chain h3
  have h5 := ThabitCheckpoint195903Part04.advance_chain h4
  have h6 := ThabitCheckpoint195903Part05.advance_chain h5
  have h7 := ThabitCheckpoint195903Part06.advance_chain h6
  have h8 := ThabitCheckpoint195903Part07.advance_chain h7
  have h9 := ThabitCheckpoint195903Part08.advance_chain h8
  have h10 := ThabitCheckpoint195903Part09.advance_chain h9
  have h11 := ThabitCheckpoint195903Part10.advance_chain h10
  have h12 := ThabitCheckpoint195903Part11.advance_chain h11
  exact composite h12 (by decide +kernel)

#print axioms first_composite
end ThabitCheckpoint195903
