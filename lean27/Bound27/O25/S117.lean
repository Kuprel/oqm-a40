import Bound27.Marked
import Bound27.D25.S117

/-! System 117 of the 25-input bound with its assumptions (s1 r8 r12 e5, minimum 6). -/

namespace Bound27.O25.S117
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.merged (.d 2) 2), (.merged (.d 2) 3), (.blk .e5)], 6, none, []⟩, D25.S117.sys, D25.S117.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S117.chk
end Bound27.O25.S117
