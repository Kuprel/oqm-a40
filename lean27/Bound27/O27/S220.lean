import Bound27.Marked
import Bound27.D27.S220

/-! System 220 of the 27-input bound with its assumptions (w6 d4 e5, minimum 6). -/

namespace Bound27.O27.S220
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.blk (.d 2)), (.blk .e5)], 6, [(.exact [1, 1, 0, 3, 1], true), (.exact [1, 1, 2, 0, 2], true), (.exact [1, 1, 3, 0, 1], true), (.exact [1, 2, 0, 3, 0], true), (.exact [1, 2, 2, 0, 1], true), (.exact [1, 2, 3, 0, 0], true), (.exact [1, 3, 2, 0, 0], true)]⟩, D27.S220.sys, D27.S220.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S220.chk
end Bound27.O27.S220
