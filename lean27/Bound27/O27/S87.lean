import Bound27.Marked
import Bound27.D27.S87

/-! System 87 of the 27-input bound with its assumptions (s1 d10 d12, minimum 4). -/

namespace Bound27.O27.S87
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 5)), (.blk (.d 6))], 4, none, []⟩, D27.S87.sys, D27.S87.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S87.chk
end Bound27.O27.S87
