import Bound27.Marked
import Bound27.D27.S13

/-! System 13 of the 27-input bound with its assumptions (d4 e7, minimum 4). -/

namespace Bound27.O27.S13
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 2)), (.blk .e7)], 4, none, []⟩, D27.S13.sys, D27.S13.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S13.chk
end Bound27.O27.S13
