import Bound27.Marked
import Bound27.D25.S130

/-! System 130 of the 25-input bound with its assumptions (c6_4, minimum 6). -/

namespace Bound27.O25.S130
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[], 6, []⟩, D25.S130.sys, D25.S130.certs⟩
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S130.chk
end Bound27.O25.S130
