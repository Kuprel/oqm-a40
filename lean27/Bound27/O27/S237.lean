import Bound27.Marked
import Bound27.D27.S237

/-! System 237 of the 27-input bound with its assumptions (c6_2, minimum 6). -/

namespace Bound27.O27.S237
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[], 6, []⟩, D27.S237.sys, D27.S237.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S237.chk
end Bound27.O27.S237
