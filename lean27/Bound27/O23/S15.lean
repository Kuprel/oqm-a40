import Bound27.Marked
import Bound27.D23.S15

/-! System 15 of the 23-input bound with its assumptions (e5, minimum 4). -/

namespace Bound27.O23.S15
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk .e5)], 4, none, []⟩, D23.S15.sys, D23.S15.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 14 := rfl
theorem chk : checkSys itab14 entry.sys entry.certs = true := D23.S15.chk
end Bound27.O23.S15
