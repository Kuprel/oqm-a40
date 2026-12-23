import Bound27.Marked
import Bound27.D27.S226

/-! System 226 of the 27-input bound with its assumptions (s1 d4 e5 u18, minimum 6). -/

namespace Bound27.O27.S226
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 2)), (.blk .e5), (.merged (.d 3) 3)], 6, none, []⟩, D27.S226.sys, D27.S226.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S226.chk
end Bound27.O27.S226
