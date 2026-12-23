import Bound27.Marked
import Bound27.D25.S85

/-! System 85 of the 25-input bound with its assumptions (p10, minimum 6). -/

namespace Bound27.O25.S85
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[], 6, []⟩, D25.S85.sys, D25.S85.certs⟩
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S85.chk
end Bound27.O25.S85
