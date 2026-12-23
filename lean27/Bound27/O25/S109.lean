import Bound27.Marked
import Bound27.D25.S109

/-! System 109 of the 25-input bound with its assumptions (w6 r20, minimum 6). -/

namespace Bound27.O25.S109
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 5)], 6, [(.avoid, false)]⟩, D25.S109.sys, D25.S109.certs⟩
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S109.chk
end Bound27.O25.S109
