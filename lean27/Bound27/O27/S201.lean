import Bound27.Marked
import Bound27.D27.S201

/-! System 201 of the 27-input bound with its assumptions (c44_22 e5, minimum 6). -/

namespace Bound27.O27.S201
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.blk .e5)], 6, []⟩, D27.S201.sys, D27.S201.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S201.chk
end Bound27.O27.S201
