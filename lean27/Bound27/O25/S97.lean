import Bound27.Marked
import Bound27.D25.S97

/-! System 97 of the 25-input bound with its assumptions (w6 r12, minimum 6). -/

namespace Bound27.O25.S97
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 3)], 6, [(.avoid, false)]⟩, D25.S97.sys, D25.S97.certs⟩
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S97.chk
end Bound27.O25.S97
