import Bound27.Marked
import Bound27.D27.S335

/-! System 335 of the 27-input bound with its assumptions (c6_4 d4 u12, minimum 6). -/

namespace Bound27.O27.S335
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.blk (.d 2)), (.merged (.d 3) 2)], 6, []⟩, D27.S335.sys, D27.S335.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S335.chk
end Bound27.O27.S335
