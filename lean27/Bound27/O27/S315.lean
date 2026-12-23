import Bound27.Marked
import Bound27.D27.S315

/-! System 315 of the 27-input bound with its assumptions (c46_23 d4 d6, minimum 6). -/

namespace Bound27.O27.S315
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.blk (.d 2)), (.blk (.d 3))], 6, []⟩, D27.S315.sys, D27.S315.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S315.chk
end Bound27.O27.S315
