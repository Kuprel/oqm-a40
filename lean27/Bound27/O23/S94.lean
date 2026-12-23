import Bound27.Marked
import Bound27.D23.S94

/-! System 94 of the 23-input bound with its assumptions (s1 w6, minimum 6). -/

namespace Bound27.O23.S94
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, .w6], 6, none, []⟩, D23.S94.sys, D23.S94.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 24 := rfl
theorem chk : checkSys itab24 entry.sys entry.certs = true := D23.S94.chk
end Bound27.O23.S94
