import Bound27.Marked
import Bound27.D23.S30

/-! System 30 of the 23-input bound with its assumptions (d14, minimum 4). -/

namespace Bound27.O23.S30
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 7))], 4, none, []⟩, D23.S30.sys, D23.S30.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 16 := rfl
theorem chk : checkSys itab16 entry.sys entry.certs = true := D23.S30.chk
end Bound27.O23.S30
