import Bound27.Marked
import Bound27.D27.S52

/-! System 52 of the 27-input bound with its assumptions (e5 u12, minimum 4). -/

namespace Bound27.O27.S52
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk .e5), (.merged (.d 3) 2)], 4, (some 4), []⟩, D27.S52.sys, D27.S52.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S52.chk
end Bound27.O27.S52
