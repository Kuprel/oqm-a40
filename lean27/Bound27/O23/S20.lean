import Bound27.Marked
import Bound27.D23.S20

/-! System 20 of the 23-input bound with its assumptions (d12, minimum 4). -/

namespace Bound27.O23.S20
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 6))], 4, none, []⟩, D23.S20.sys, D23.S20.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 14 := rfl
theorem chk : checkSys itab14 entry.sys entry.certs = true := D23.S20.chk
end Bound27.O23.S20
