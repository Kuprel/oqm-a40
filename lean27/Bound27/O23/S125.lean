import Bound27.Marked
import Bound27.D23.S125

/-! System 125 of the 23-input bound with its assumptions (e5 d16, minimum 4). -/

namespace Bound27.O23.S125
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk .e5), (.blk (.d 8))], 4, none, []⟩, D23.S125.sys, D23.S125.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 24 := rfl
theorem chk : checkSys itab24 entry.sys entry.certs = true := D23.S125.chk
end Bound27.O23.S125
