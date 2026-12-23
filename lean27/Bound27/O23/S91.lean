import Bound27.Marked
import Bound27.D23.S91

/-! System 91 of the 23-input bound with its assumptions (s1 d6 d6, minimum 4). -/

namespace Bound27.O23.S91
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 3)), (.blk (.d 3))], 4, none, []⟩, D23.S91.sys, D23.S91.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 22 := rfl
theorem chk : checkSys itab22 entry.sys entry.certs = true := D23.S91.chk
end Bound27.O23.S91
