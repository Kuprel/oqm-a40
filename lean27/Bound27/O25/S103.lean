import Bound27.Marked
import Bound27.D25.S103

/-! System 103 of the 25-input bound with its assumptions (w6 r16, minimum 6). -/

namespace Bound27.O25.S103
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 4)], 6, [(.avoid, false)]⟩, D25.S103.sys, D25.S103.certs⟩
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S103.chk
end Bound27.O25.S103
