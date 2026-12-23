import Bound27.Marked
import Bound27.D25.S74

/-! System 74 of the 25-input bound with its assumptions (s1 d6 d6, minimum 4). -/

namespace Bound27.O25.S74
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 3)), (.blk (.d 3))], 4, (some 2), []⟩, D25.S74.sys, D25.S74.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S74.chk
end Bound27.O25.S74
