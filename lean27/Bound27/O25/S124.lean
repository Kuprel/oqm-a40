import Bound27.Marked
import Bound27.D25.S124

/-! System 124 of the 25-input bound with its assumptions (s1 d4 d6 v15, minimum 6). -/

namespace Bound27.O25.S124
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 2)), (.blk (.d 3)), (.merged .e5 3)], 6, none, []⟩, D25.S124.sys, D25.S124.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 26 := rfl
theorem chk : checkSys itab26 entry.sys entry.certs = true := D25.S124.chk
end Bound27.O25.S124
