import Bound27.Marked
import Bound27.D27.S193

/-! System 193 of the 27-input bound with its assumptions (s1 r12 e5 d6, minimum 6). -/

namespace Bound27.O27.S193
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[.s1, (.merged (.d 2) 3), (.blk .e5), (.blk (.d 3))], 6, none, []⟩, D27.S193.sys, D27.S193.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S193.chk
end Bound27.O27.S193
