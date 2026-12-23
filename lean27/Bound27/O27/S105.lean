import Bound27.Marked
import Bound27.D27.S105

/-! System 105 of the 27-input bound with its assumptions (s1 d8 d8 d8, minimum 4). -/

namespace Bound27.O27.S105
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 4)), (.blk (.d 4)), (.blk (.d 4))], 4, none, []⟩, D27.S105.sys, D27.S105.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S105.chk
end Bound27.O27.S105
