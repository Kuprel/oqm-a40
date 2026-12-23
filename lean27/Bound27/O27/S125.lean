import Bound27.Marked
import Bound27.D27.S125

/-! System 125 of the 27-input bound with its assumptions (zc0d52e3fc00d, minimum 6). -/

namespace Bound27.O27.S125
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[], 6, []⟩, D27.S125.sys, D27.S125.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S125.chk
end Bound27.O27.S125
