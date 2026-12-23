import Bound27.Marked
import Bound27.D25.S82

/-! System 82 of the 25-input bound with its assumptions (s1 e5 e5 e5, minimum 4). -/

namespace Bound27.O25.S82
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk .e5), (.blk .e5), (.blk .e5)], 4, (some 2), []⟩, D25.S82.sys, D25.S82.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S82.chk
end Bound27.O25.S82
