import ThabitCheckpoint198018Part00
import ThabitCheckpoint198018Part01
import ThabitCheckpoint198018Part02
import ThabitCheckpoint198018Part03
import ThabitCheckpoint198018Part04
import ThabitCheckpoint198018Part05
import ThabitCheckpoint198018Part06
import ThabitCheckpoint198018Part07
import ThabitCheckpoint198018Part08
import ThabitCheckpoint198018Part09
import ThabitCheckpoint198018Part10
import ThabitCheckpoint198018Part11
import ThabitCheckpoint198018Part12

/-! Join separately verified segments of the Fermat calculation. -/
namespace ThabitCheckpoint198018
open ThabitFermatCheckpoint
set_option exponentiation.threshold 400000
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem first_composite : ¬ (ThabitNumber.thabitNumber 198018).Prime := by
  have h0 := start 198018
  have h1 := ThabitCheckpoint198018Part00.advance_chain h0
  have h2 := ThabitCheckpoint198018Part01.advance_chain h1
  have h3 := ThabitCheckpoint198018Part02.advance_chain h2
  have h4 := ThabitCheckpoint198018Part03.advance_chain h3
  have h5 := ThabitCheckpoint198018Part04.advance_chain h4
  have h6 := ThabitCheckpoint198018Part05.advance_chain h5
  have h7 := ThabitCheckpoint198018Part06.advance_chain h6
  have h8 := ThabitCheckpoint198018Part07.advance_chain h7
  have h9 := ThabitCheckpoint198018Part08.advance_chain h8
  have h10 := ThabitCheckpoint198018Part09.advance_chain h9
  have h11 := ThabitCheckpoint198018Part10.advance_chain h10
  have h12 := ThabitCheckpoint198018Part11.advance_chain h11
  have h13 := ThabitCheckpoint198018Part12.advance_chain h12
  exact composite h13 (by decide +kernel)

#print axioms first_composite
end ThabitCheckpoint198018
