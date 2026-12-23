import Bound27.Marked
import Bound27.D25.S43

/-! System 43 of the 25-input bound with its assumptions (d6 e7, minimum 4). -/

namespace Bound27.O25.S43
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 3)), (.blk .e7)], 4, none, []⟩, D25.S43.sys, D25.S43.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S43.chk
end Bound27.O25.S43
