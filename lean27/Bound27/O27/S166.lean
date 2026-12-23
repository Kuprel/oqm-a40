import Bound27.Marked
import Bound27.D27.S166

/-! System 166 of the 27-input bound with its assumptions (c48_22 r12, minimum 6). -/

namespace Bound27.O27.S166
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 3)], 6, []⟩, D27.S166.sys, D27.S166.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S166.chk
end Bound27.O27.S166
