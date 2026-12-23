import Bound27.Marked
import Bound27.D27.S229

/-! System 229 of the 27-input bound with its assumptions (s1 d4 v10 d6 e7, minimum 6). -/

namespace Bound27.O27.S229
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.blk (.d 2)), (.merged .e5 2), (.blk (.d 3)), (.blk .e7)], 6, none, []⟩, D27.S229.sys, D27.S229.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S229.chk
end Bound27.O27.S229
