import Bound27.Marked
import Bound27.D23.S10

/-! System 10 of the 23-input bound with its assumptions (d8, minimum 4). -/

namespace Bound27.O23.S10
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 4))], 4, none, []⟩, D23.S10.sys, D23.S10.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 12 := rfl
theorem chk : checkSys itab12 entry.sys entry.certs = true := D23.S10.chk
end Bound27.O23.S10
