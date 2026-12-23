import Bound27.Marked
import Bound27.D27.S184

/-! System 184 of the 27-input bound with its assumptions (s1 r12 d6 d8, minimum 6). -/

namespace Bound27.O27.S184
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.merged (.d 2) 3), (.blk (.d 3)), (.blk (.d 4))], 6, none, []⟩, D27.S184.sys, D27.S184.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S184.chk
end Bound27.O27.S184
