import Bound27.Marked
import Bound27.D27.S238

/-! System 238 of the 27-input bound with its assumptions (c6_3, minimum 6). -/

namespace Bound27.O27.S238
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[], 6, []⟩, D27.S238.sys, D27.S238.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S238.chk
end Bound27.O27.S238
