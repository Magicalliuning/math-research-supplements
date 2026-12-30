import ThabitCheckpoint198138Part00
import ThabitCheckpoint198138Part01
import ThabitCheckpoint198138Part02
import ThabitCheckpoint198138Part03
import ThabitCheckpoint198138Part04
import ThabitCheckpoint198138Part05
import ThabitCheckpoint198138Part06
import ThabitCheckpoint198138Part07
import ThabitCheckpoint198138Part08
import ThabitCheckpoint198138Part09
import ThabitCheckpoint198138Part10
import ThabitCheckpoint198138Part11
import ThabitCheckpoint198138Part12

/-! Join separately verified segments of the Fermat calculation. -/
namespace ThabitCheckpoint198138
open ThabitFermatCheckpoint
set_option exponentiation.threshold 400000
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem first_composite : ¬ (ThabitNumber.thabitNumber 198138).Prime := by
  have h0 := start 198138
  have h1 := ThabitCheckpoint198138Part00.advance_chain h0
  have h2 := ThabitCheckpoint198138Part01.advance_chain h1
  have h3 := ThabitCheckpoint198138Part02.advance_chain h2
  have h4 := ThabitCheckpoint198138Part03.advance_chain h3
  have h5 := ThabitCheckpoint198138Part04.advance_chain h4
  have h6 := ThabitCheckpoint198138Part05.advance_chain h5
  have h7 := ThabitCheckpoint198138Part06.advance_chain h6
  have h8 := ThabitCheckpoint198138Part07.advance_chain h7
  have h9 := ThabitCheckpoint198138Part08.advance_chain h8
  have h10 := ThabitCheckpoint198138Part09.advance_chain h9
  have h11 := ThabitCheckpoint198138Part10.advance_chain h10
  have h12 := ThabitCheckpoint198138Part11.advance_chain h11
  have h13 := ThabitCheckpoint198138Part12.advance_chain h12
  exact composite h13 (by decide +kernel)

#print axioms first_composite
end ThabitCheckpoint198138
