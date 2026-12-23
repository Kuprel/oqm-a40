import Bound27.Marked
import Bound27.D25.S72

/-! System 72 of the 25-input bound with its assumptions (s1 r8 e5, minimum 4). -/

namespace Bound27.O25.S72
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.merged (.d 2) 2), (.blk .e5)], 4, (some 1), []⟩, D25.S72.sys, D25.S72.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S72.chk
end Bound27.O25.S72
