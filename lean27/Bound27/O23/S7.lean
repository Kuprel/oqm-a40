import Bound27.Marked
import Bound27.D23.S7

/-! System 7 of the 23-input bound with its assumptions (e5, minimum 4). -/

namespace Bound27.O23.S7
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk .e5)], 4, none, []⟩, D23.S7.sys, D23.S7.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 12 := rfl
theorem chk : checkSys itab12 entry.sys entry.certs = true := D23.S7.chk
end Bound27.O23.S7
