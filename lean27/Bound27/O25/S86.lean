import Bound27.Marked
import Bound27.D25.S86

/-! System 86 of the 25-input bound with its assumptions (s1 d4, minimum 6). -/

namespace Bound27.O25.S86
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 2))], 6, none, [(.no6, false)]⟩, D25.S86.sys, D25.S86.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S86.chk
end Bound27.O25.S86
