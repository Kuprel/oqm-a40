import Bound27.Marked
import Bound27.D25.S137

/-! System 137 of the 25-input bound with its assumptions (s1 v20, minimum 6). -/

namespace Bound27.O25.S137
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.merged .e5 4)], 6, none, []⟩, D25.S137.sys, D25.S137.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S137.chk
end Bound27.O25.S137
