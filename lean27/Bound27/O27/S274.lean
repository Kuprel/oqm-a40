import Bound27.Marked
import Bound27.D27.S274

/-! System 274 of the 27-input bound with its assumptions (w6 r20, minimum 6). -/

namespace Bound27.O27.S274
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 5)], 6, [(.exact [1, 1, 2, 2], true), (.exact [1, 1, 3, 1], true), (.exact [1, 1, 4, 0], true), (.exact [1, 2, 2, 1], true), (.exact [1, 2, 3, 0], true), (.exact [1, 3, 2, 0], true)]⟩, D27.S274.sys, D27.S274.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S274.chk
end Bound27.O27.S274
