import Bound27.Marked
import Bound27.D23.S4

/-! System 4 of the 23-input bound with its assumptions (s1, minimum 3). -/

namespace Bound27.O23.S4
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1], 3, none, []⟩, D23.S4.sys, D23.S4.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 10 := rfl
theorem chk : checkSys itab10 entry.sys entry.certs = true := D23.S4.chk
end Bound27.O23.S4
