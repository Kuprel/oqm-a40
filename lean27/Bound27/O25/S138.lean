import Bound27.Marked
import Bound27.D25.S138

/-! System 138 of the 25-input bound with its assumptions (s1 v25, minimum 6). -/

namespace Bound27.O25.S138
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.merged .e5 5)], 6, none, []⟩, D25.S138.sys, D25.S138.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S138.chk
end Bound27.O25.S138
