import Bound27.Marked
import Bound27.D25.S79

/-! System 79 of the 25-input bound with its assumptions (s1 e5 d6 d8, minimum 4). -/

namespace Bound27.O25.S79
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk .e5), (.blk (.d 3)), (.blk (.d 4))], 4, none, []⟩, D25.S79.sys, D25.S79.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S79.chk
end Bound27.O25.S79
