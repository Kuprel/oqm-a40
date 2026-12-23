import Bound27.Marked
import Bound27.D27.S264

/-! System 264 of the 27-input bound with its assumptions (c4_2 r12, minimum 6). -/

namespace Bound27.O27.S264
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 3)], 6, [(.exact [1, 0, 1, 2, 2], true)]⟩, D27.S264.sys, D27.S264.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S264.chk
end Bound27.O27.S264
