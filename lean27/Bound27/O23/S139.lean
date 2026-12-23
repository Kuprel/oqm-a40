import Bound27.Marked
import Bound27.D23.S139

/-! System 139 of the 23-input bound with its assumptions (e5 e5, minimum 4). -/

namespace Bound27.O23.S139
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk .e5), (.blk .e5)], 4, (some 8), []⟩, D23.S139.sys, D23.S139.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 24 := rfl
theorem chk : checkSys itab24 entry.sys entry.certs = true := D23.S139.chk
end Bound27.O23.S139
