import Bound27.Marked
import Bound27.D27.S129

/-! System 129 of the 27-input bound with its assumptions (z73a0e7f62ecb d4, minimum 6). -/

namespace Bound27.O27.S129
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.blk (.d 2))], 6, []⟩, D27.S129.sys, D27.S129.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S129.chk
end Bound27.O27.S129
