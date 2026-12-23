import Bound27.Marked
import Bound27.D23.S122

/-! System 122 of the 23-input bound with its assumptions (d4 d18, minimum 4). -/

namespace Bound27.O23.S122
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 2)), (.blk (.d 9))], 4, none, []⟩, D23.S122.sys, D23.S122.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 24 := rfl
theorem chk : checkSys itab24 entry.sys entry.certs = true := D23.S122.chk
end Bound27.O23.S122
