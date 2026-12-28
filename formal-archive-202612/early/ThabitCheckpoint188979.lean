import ThabitCheckpoint188979Part00
import ThabitCheckpoint188979Part01
import ThabitCheckpoint188979Part02
import ThabitCheckpoint188979Part03
import ThabitCheckpoint188979Part04
import ThabitCheckpoint188979Part05
import ThabitCheckpoint188979Part06
import ThabitCheckpoint188979Part07
import ThabitCheckpoint188979Part08
import ThabitCheckpoint188979Part09
import ThabitCheckpoint188979Part10
import ThabitCheckpoint188979Part11

/-! Join separately verified segments of the Fermat calculation. -/
namespace ThabitCheckpoint188979
open ThabitFermatCheckpoint
set_option exponentiation.threshold 400000
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem first_composite : ¬ (ThabitNumber.thabitNumber 188979).Prime := by
  have h0 := start 188979
  have h1 := ThabitCheckpoint188979Part00.advance_chain h0
  have h2 := ThabitCheckpoint188979Part01.advance_chain h1
  have h3 := ThabitCheckpoint188979Part02.advance_chain h2
  have h4 := ThabitCheckpoint188979Part03.advance_chain h3
  have h5 := ThabitCheckpoint188979Part04.advance_chain h4
  have h6 := ThabitCheckpoint188979Part05.advance_chain h5
  have h7 := ThabitCheckpoint188979Part06.advance_chain h6
  have h8 := ThabitCheckpoint188979Part07.advance_chain h7
  have h9 := ThabitCheckpoint188979Part08.advance_chain h8
  have h10 := ThabitCheckpoint188979Part09.advance_chain h9
  have h11 := ThabitCheckpoint188979Part10.advance_chain h10
  have h12 := ThabitCheckpoint188979Part11.advance_chain h11
  exact composite h12 (by decide +kernel)

#print axioms first_composite
end ThabitCheckpoint188979
