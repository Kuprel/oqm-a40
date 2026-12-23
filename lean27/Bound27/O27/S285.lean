import Bound27.Marked
import Bound27.D27.S285

/-! System 285 of the 27-input bound with its assumptions (c6_4 r16, minimum 6). -/

namespace Bound27.O27.S285
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[(.merged (.d 2) 4)], 6, []⟩, D27.S285.sys, D27.S285.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S285.chk
end Bound27.O27.S285
