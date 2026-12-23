import Bound27.Marked
import Bound27.D27.S230

/-! System 230 of the 27-input bound with its assumptions (s1 d4 v15 d6, minimum 6). -/

namespace Bound27.O27.S230
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 2)), (.merged .e5 3), (.blk (.d 3))], 6, none, []⟩, D27.S230.sys, D27.S230.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S230.chk
end Bound27.O27.S230
