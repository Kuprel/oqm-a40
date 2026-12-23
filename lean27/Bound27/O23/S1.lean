import Bound27.Marked
import Bound27.D23.S1

/-! System 1 of the 23-input bound with its assumptions (s1, minimum 3). -/

namespace Bound27.O23.S1
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1], 3, none, []⟩, D23.S1.sys, D23.S1.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 4 := rfl
theorem chk : checkSys itab4 entry.sys entry.certs = true := D23.S1.chk
end Bound27.O23.S1
