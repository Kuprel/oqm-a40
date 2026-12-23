import Bound27.Marked
import Bound27.D27.S58

/-! System 58 of the 27-input bound with its assumptions (e5 d4 e5, minimum 4). -/

namespace Bound27.O27.S58
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk .e5), (.blk (.d 2)), (.blk .e5)], 4, (some 3), []⟩, D27.S58.sys, D27.S58.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 28 := rfl
theorem chk : checkSys itab28 entry.sys entry.certs = true := D27.S58.chk
end Bound27.O27.S58
