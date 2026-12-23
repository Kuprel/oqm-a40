import Bound27.Marked
import Bound27.D27.S95

/-! System 95 of the 27-input bound with its assumptions (s1 d4 u12, minimum 4). -/

namespace Bound27.O27.S95
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 2)), (.merged (.d 3) 2)], 4, (some 0), []⟩, D27.S95.sys, D27.S95.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S95.chk
end Bound27.O27.S95
