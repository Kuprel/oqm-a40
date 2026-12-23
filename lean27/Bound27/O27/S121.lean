import Bound27.Marked
import Bound27.D27.S121

/-! System 121 of the 27-input bound with its assumptions (z37c97fc6a1f7 d4, minimum 6). -/

namespace Bound27.O27.S121
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.blk (.d 2))], 6, [(.exact [1, 0, 2, 2, 1], true), (.exact [1, 0, 2, 3, 0], true), (.exact [1, 1, 1, 2, 1], true), (.exact [1, 1, 1, 3, 0], true), (.exact [1, 2, 0, 2, 1], true), (.exact [1, 2, 0, 3, 0], true), (.exact [1, 2, 1, 2, 0], true), (.exact [1, 3, 0, 2, 0], true)]⟩, D27.S121.sys, D27.S121.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S121.chk
end Bound27.O27.S121
