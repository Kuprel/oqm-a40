import Bound27.Marked
import Bound27.D23.S149

/-! System 149 of the 23-input bound with its assumptions (s1 d6 r8, minimum 4). -/

namespace Bound27.O23.S149
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 3)), (.merged (.d 2) 2)], 4, (some 2), []⟩, D23.S149.sys, D23.S149.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 24 := rfl
theorem chk : checkSys itab24 entry.sys entry.certs = true := D23.S149.chk
end Bound27.O23.S149
