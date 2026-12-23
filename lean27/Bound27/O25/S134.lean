import Bound27.Marked
import Bound27.D25.S134

/-! System 134 of the 25-input bound with its assumptions (s1 u18 e5, minimum 6). -/

namespace Bound27.O25.S134
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.merged (.d 3) 3), (.blk .e5)], 6, none, []⟩, D25.S134.sys, D25.S134.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S134.chk
end Bound27.O25.S134
