import Bound27.Marked
import Bound27.D27.S281

/-! System 281 of the 27-input bound with its assumptions (c4_2 r12 d6, minimum 6). -/

namespace Bound27.O27.S281
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 3), (.blk (.d 3))], 6, []⟩, D27.S281.sys, D27.S281.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S281.chk
end Bound27.O27.S281
