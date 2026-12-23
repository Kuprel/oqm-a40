import Bound27.Marked
import Bound27.D27.S25

/-! System 25 of the 27-input bound with its assumptions (d6, minimum 4). -/

namespace Bound27.O27.S25
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 3))], 4, (some 3), []⟩, D27.S25.sys, D27.S25.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S25.chk
end Bound27.O27.S25
