import Bound27.Marked
import Bound27.D27.S65

/-! System 65 of the 27-input bound with its assumptions (s1 d14, minimum 4). -/

namespace Bound27.O27.S65
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 7))], 4, (some 12), []⟩, D27.S65.sys, D27.S65.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S65.chk
end Bound27.O27.S65
