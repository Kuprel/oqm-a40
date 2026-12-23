import Bound27.Marked
import Bound27.D27.S336

/-! System 336 of the 27-input bound with its assumptions (w6 d4 u18, minimum 6). -/

namespace Bound27.O27.S336
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.blk (.d 2)), (.merged (.d 3) 3)], 6, [(.exact [1, 1, 0, 4, 0], true), (.exact [1, 1, 2, 2, 0], true), (.exact [1, 2, 0, 3, 0], true), (.exact [1, 2, 3, 0, 0], true), (.exact [1, 3, 0, 2, 0], true), (.exact [1, 3, 2, 0, 0], true)]⟩, D27.S336.sys, D27.S336.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S336.chk
end Bound27.O27.S336
