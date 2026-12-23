import Bound27.Marked
import Bound27.D23.S46

/-! System 46 of the 23-input bound with its assumptions (d6, minimum 4). -/

namespace Bound27.O23.S46
open Bound27 Bound27.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
noncomputable def entry : Entry :=
  ⟨⟨[(.blk (.d 3))], 4, none, []⟩, D23.S46.sys, D23.S46.certs⟩
theorem ok : entry.ok = true := by decide +kernel
theorem hN : entry.sys.N = 20 := rfl
theorem chk : checkSys itab20 entry.sys entry.certs = true := D23.S46.chk
end Bound27.O23.S46
