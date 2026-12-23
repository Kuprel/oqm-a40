import Bound27.Marked
import Bound27.D27.S332

/-! System 332 of the 27-input bound with its assumptions (c66_23 d4 d6, minimum 6). -/

namespace Bound27.O27.S332
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.blk (.d 2)), (.blk (.d 3))], 6, []⟩, D27.S332.sys, D27.S332.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S332.chk
end Bound27.O27.S332
