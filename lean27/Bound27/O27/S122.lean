import Bound27.Marked
import Bound27.D27.S122

/-! System 122 of the 27-input bound with its assumptions (c4_2, minimum 6). -/

namespace Bound27.O27.S122
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : DEntry :=
  ⟨⟨[], 6, [(.exact [1, 0, 1, 4], true)]⟩, D27.S122.sys, D27.S122.certs⟩
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S122.chk
end Bound27.O27.S122
