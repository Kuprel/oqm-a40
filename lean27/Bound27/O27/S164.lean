import Bound27.Marked
import Bound27.D27.S164

/-! System 164 of the 27-input bound with its assumptions (c44_22 r8 d8, minimum 6). -/

namespace Bound27.O27.S164
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 2), (.blk (.d 4))], 6, []⟩, D27.S164.sys, D27.S164.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S164.chk
end Bound27.O27.S164
